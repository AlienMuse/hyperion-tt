//! Values, closures and normalisation by evaluation.
//!
//! Evaluation never substitutes in syntax: closures capture environments and
//! evaluation proceeds structurally, so the cost of a term is linear in its
//! value graph rather than exponential in its depth.
//!
//! The environment has two sorts: ordinary values and dimension values. De
//! Bruijn indices for ordinary variables and for dimension variables are
//! counted in their own namespaces.

use std::collections::HashMap;
use std::rc::Rc;

use crate::arena::{Arena, Tag, TermId, internal};
use crate::core::{Budget, Failure, Kind, MEMO_CAPACITY, MemoHasher, check_depth};
use crate::face::{Dim, Face, Formula, Solver};
use crate::package::Global;

/// De Bruijn level counters for ordinary and dimension binders.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Levels {
    pub(crate) ord: u32,
    pub(crate) dim: u32,
}

impl Levels {
    pub(crate) fn new(ord: u32, dim: u32) -> Self {
        Self { ord, dim }
    }
}

pub(crate) enum EnvEntry {
    Ordinary(Rc<Val>),
    Dimension(Dim),
}

pub(crate) struct EnvNode {
    pub(crate) head: EnvEntry,
    pub(crate) tail: Env,
}

/// A closure environment, a persistent list. Index 0 is the nearest binder of
/// the corresponding sort.
pub(crate) type Env = Option<Rc<EnvNode>>;

pub(crate) fn env_cons_ord(head: Rc<Val>, tail: &Env) -> Env {
    Some(Rc::new(EnvNode {
        head: EnvEntry::Ordinary(head),
        tail: tail.clone(),
    }))
}

pub(crate) fn env_cons_dim(head: Dim, tail: &Env) -> Env {
    Some(Rc::new(EnvNode {
        head: EnvEntry::Dimension(head),
        tail: tail.clone(),
    }))
}

fn env_get_ord(env: &Env, index: u32) -> Option<Rc<Val>> {
    let mut cursor = env;
    let mut remaining = index;
    loop {
        let node = cursor.as_ref()?;
        match &node.head {
            EnvEntry::Ordinary(value) => {
                if remaining == 0 {
                    return Some(value.clone());
                }
                remaining -= 1;
            }
            EnvEntry::Dimension(_) => {}
        }
        cursor = &node.tail;
    }
}

fn env_get_dim(env: &Env, index: u32) -> Option<Dim> {
    let mut cursor = env;
    let mut remaining = index;
    loop {
        let node = cursor.as_ref()?;
        match &node.head {
            EnvEntry::Dimension(value) => {
                if remaining == 0 {
                    return Some(value.clone());
                }
                remaining -= 1;
            }
            EnvEntry::Ordinary(_) => {}
        }
        cursor = &node.tail;
    }
}

#[derive(Clone)]
pub(crate) struct WallVal {
    pub(crate) face: Closure,
    pub(crate) term: Closure,
}

/// A semantic value.
pub(crate) enum Val {
    Univ(u32),
    Pi(Rc<Val>, Closure),
    Sigma(Rc<Val>, Closure),
    Lam(Closure),
    Pair(Rc<Val>, Rc<Val>),
    Bool,
    True,
    False,
    Nat,
    Zero,
    Suc(Rc<Val>),
    Path(Closure, Rc<Val>, Rc<Val>),
    PathLam(Closure),
    Comp {
        family: Closure,
        base: Rc<Val>,
        walls: Vec<WallVal>,
    },
    /// A stuck system split: `left` where `face` holds, `right` elsewhere.
    ///
    /// The partial elements of a CCHM system (GL.3). It only survives when the
    /// ambient dimensions leave the face undecided.
    FSplit {
        face: Face,
        left: Rc<Val>,
        right: Rc<Val>,
    },
    Glue {
        face: Face,
        ty: Rc<Val>,
        base: Rc<Val>,
        fwd: Rc<Val>,
        /// The inverse of a four-field equivalence, when the record has the
        /// legacy four-field shape.
        inv: Option<Rc<Val>>,
        /// The two homotopies of a four-field equivalence, when supplied.
        /// Legacy two-field isomorphisms leave them absent.
        eta: Option<Rc<Val>>,
        eps: Option<Rc<Val>>,
        /// The contraction proof of a paper-style equivalence
        /// `Σ(f). isEquiv f`; also covers the legacy two-field inverse, which
        /// is applied like an `isEquiv` and yields a non-pair.
        is_equiv: Option<Rc<Val>>,
        /// Whether the base type mentions no ambient dimension variable.
        /// Only such bases support the wall-free Glue composition rule.
        base_constant: bool,
    },
    GlueElem {
        face: Face,
        term: Rc<Val>,
        base: Rc<Val>,
    },
    Unglue(Rc<Val>),
    /// A `bool-elim` stuck on a value that is not a constructor (a composition,
    /// a glue element, ...). Partial elements fed to the glue composition are
    /// only typed on their faces, so elimination on them must stay stuck
    /// rather than reject the whole evaluation.
    StuckBoolElim {
        motive: Closure,
        yes: Rc<Val>,
        no: Rc<Val>,
        scrutinee: Rc<Val>,
    },
    Two,
    Two0,
    Two1,
    Vertex(Dim),
    Le(Rc<Val>, Rc<Val>),
    Empty,
    EmptyElim(Rc<Val>, Rc<Val>),
    /// An extension type over `arity` directed dimensions: a tope, a family
    /// and the boundary walls. The tope, the family and every wall bind the
    /// shape's dimensions left to right, so the first one sits deepest.
    Ext {
        arity: u8,
        phi: Closure,
        family: Closure,
        walls: Vec<WallVal>,
    },
    /// An extension abstraction binding `arity` directed dimensions.
    ExtLam {
        arity: u8,
        body: Closure,
    },
    /// An extension type over the interval type `Two`.
    TExt {
        arity: u8,
        phi: Closure,
        family: Closure,
        walls: Vec<WallVal>,
    },
    /// An abstraction over `arity` ordinary variables of type `Two`.
    TExtLam {
        arity: u8,
        body: Closure,
    },
    /// Tope-disjunction elimination, stuck until a branch is decided. The
    /// two topes are in canonical form over absolute levels of the sort named
    /// by `sort`.
    RecOr {
        sort: Sort,
        phi: crate::ext::Tope,
        psi: crate::ext::Tope,
        left: Rc<Val>,
        right: Rc<Val>,
    },
    /// A HIT applied to parameters; a type former while some are missing.
    Hit {
        decl: u32,
        params: Vec<Rc<Val>>,
    },
    /// A constructor off its boundary: parameters and arguments, then dims.
    Con {
        decl: u32,
        ctor: u32,
        terms: Vec<Rc<Val>>,
        dims: Vec<Dim>,
    },
    /// A stuck `trans` in a HIT family; the closures share one environment.
    HTrans {
        family: Closure,
        face: Closure,
        base: Rc<Val>,
    },
    /// A stuck HIT elimination; motive and cases share one environment.
    HElim {
        motive: Closure,
        cases: Closure,
        scrutinee: Rc<Val>,
    },
    Ne(Neutral),
}

#[derive(Clone)]
pub(crate) struct Closure {
    pub(crate) env: Env,
    pub(crate) body: TermId,
}

#[derive(Clone)]
pub(crate) struct Neutral {
    pub(crate) head: Head,
    pub(crate) spine: Vec<Spine>,
    /// The type of the neutral, when the context records it. Path and
    /// extension applications consult it to compute the judgemental endpoint
    /// equations `p 0 = a` and `p 1 = b` of CCHM.
    pub(crate) ty: Option<Rc<Val>>,
}

#[derive(Clone)]
pub(crate) enum Head {
    /// A de Bruijn *level*.
    Var(u32),
    Global(u32),
    /// A stuck composition (`Val::Comp`) used as the head of an elimination.
    ///
    /// `comp` in a neutral family cannot reduce, but it is still a value of
    /// the family's top face, so eliminating it must yield a neutral rather
    /// than an error (CV.13). The payload is always a `Val::Comp`.
    Stuck(Rc<Val>),
}

/// Which family of topes a stuck disjunction elimination belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sort {
    /// Directed dimensions (`Ext`, `comp`).
    Dim,
    /// Variables of the interval type (`TExt`).
    Shape,
}

#[derive(Clone)]
pub(crate) enum Spine {
    App {
        value: Rc<Val>,
        ty: Option<Rc<Val>>,
    },
    Fst,
    Snd,
    BoolElim {
        motive: Closure,
        yes: Rc<Val>,
        no: Rc<Val>,
    },
    NatElim {
        motive: Closure,
        zero: Rc<Val>,
        step: Rc<Val>,
    },
    /// A path application at a dimension. The entry keeps the path type of
    /// the subject, so that an endpoint reached by restriction still computes
    /// the judgemental equation `p 0 = a`.
    PathApp {
        dim: Dim,
        ty: Option<Rc<Val>>,
    },
    TwoElim {
        motive: Closure,
        case0: Rc<Val>,
        case1: Rc<Val>,
    },
    /// An extension application to a list of dimensions. The entry keeps the
    /// extension type of the subject for the boundary equations.
    ExtApp {
        dims: Vec<Dim>,
        ty: Option<Rc<Val>>,
    },
    /// An application of an extension element over `Two` to shape arguments.
    TExtApp {
        args: Vec<Rc<Val>>,
    },
}

/// The components of an equivalence record.
pub(crate) struct GlueParts {
    pub(crate) forward: Rc<Val>,
    pub(crate) inverse: Option<Rc<Val>>,
    pub(crate) eta: Option<Rc<Val>>,
    pub(crate) eps: Option<Rc<Val>>,
    pub(crate) is_equiv: Option<Rc<Val>>,
}

/// A fresh neutral variable at the given level.
pub(crate) fn neutral(level: u32) -> Rc<Val> {
    Rc::new(Val::Ne(Neutral {
        head: Head::Var(level),
        spine: Vec::new(),
        ty: None,
    }))
}

/// Attach the type of an application result to a neutral, when it is still
/// untyped. This is what lets `path-app p 0` compute the left endpoint of a
/// neutral path such as `p = snd c w`.
pub(crate) fn annotate_neutral(value: Rc<Val>, ty: Rc<Val>) -> Rc<Val> {
    match &*value {
        Val::Ne(neutral) => Rc::new(Val::Ne(Neutral {
            head: neutral.head.clone(),
            spine: neutral.spine.clone(),
            ty: Some(ty),
        })),
        _ => value,
    }
}

/// A neutral variable that carries its type.
pub(crate) fn neutral_typed(level: u32, ty: Rc<Val>) -> Rc<Val> {
    Rc::new(Val::Ne(Neutral {
        head: Head::Var(level),
        spine: Vec::new(),
        ty: Some(ty),
    }))
}

/// A memo entry: the source value, kept alive so its address stays unique
/// while it is a key, and the result (KN.10).
type Memo<K, R> = HashMap<K, (Rc<Val>, R), std::hash::BuildHasherDefault<MemoHasher>>;

pub(crate) struct Evaluator<'a> {
    pub(crate) arena: &'a mut Arena,
    pub(crate) globals: &'a [Global],
    pub(crate) budget: &'a mut Budget,
    /// The HIT being declared, visible to its own constructors (HIT.1).
    pub(crate) pending: Option<Rc<crate::hit::HitSpec>>,
    /// Restrictions already computed for this evaluator (KN.10), keyed by the
    /// address of the source value, the level and the target. The source is
    /// kept alive beside the result so that its address cannot be reused.
    restricted: Memo<(usize, usize, Dim), Rc<Val>>,
    /// Read-backs already computed, keyed by source address and levels
    /// (KN.10); read-back is untyped, so these two determine the term.
    quoted: Memo<(usize, u32, u32), TermId>,
    /// Evaluate earlier declarations as atoms, as if they were opaque. Only
    /// the folded read-back of a normal form sets it (RS.9).
    pub(crate) fold_globals: bool,
}

impl<'a> Evaluator<'a> {
    pub(crate) fn new(arena: &'a mut Arena, globals: &'a [Global], budget: &'a mut Budget) -> Self {
        Self {
            arena,
            globals,
            budget,
            pending: None,
            restricted: HashMap::default(),
            quoted: HashMap::default(),
            fold_globals: false,
        }
    }

    pub(crate) fn eval(&mut self, id: TermId, env: &Env, depth: u32) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        let node = self.arena.node(id);
        match node.tag {
            Tag::Univ => Ok(Rc::new(Val::Univ(node.a))),
            Tag::FSplit => crate::fsplit::eval(self, node.c, node.a, node.b, env, depth + 1),
            Tag::Bool => Ok(Rc::new(Val::Bool)),
            Tag::True => Ok(Rc::new(Val::True)),
            Tag::False => Ok(Rc::new(Val::False)),
            Tag::Nat => Ok(Rc::new(Val::Nat)),
            Tag::Zero => Ok(Rc::new(Val::Zero)),
            Tag::Var => env_get_ord(env, node.a).ok_or_else(|| {
                Failure::new(
                    Kind::IllScoped,
                    "SC.1",
                    format!("variable #{} is unbound", node.a),
                )
            }),
            Tag::Data | Tag::Ctor | Tag::Con | Tag::HitElim | Tag::HTrans | Tag::HParam => {
                crate::hit::eval(self, node, env, depth + 1)
            }
            Tag::Global if crate::hit::is_pending(self, node.a) => Ok(crate::hit::former(node.a)),
            Tag::Global => {
                let global = self.globals.get(node.a as usize).ok_or_else(|| {
                    Failure::new(
                        Kind::IllScoped,
                        "SC.2",
                        format!("global {} is forward-referenced", node.a),
                    )
                })?;
                match &global.value {
                    Some(value) if !self.fold_globals || global.hit.is_some() => Ok(value.clone()),
                    _ => Ok(Rc::new(Val::Ne(Neutral {
                        head: Head::Global(node.a),
                        spine: Vec::new(),
                        ty: Some(global.ty.clone()),
                    }))),
                }
            }
            Tag::Pi => {
                let domain = self.eval(node.a, env, depth + 1)?;
                Ok(Rc::new(Val::Pi(
                    domain,
                    Closure {
                        env: env.clone(),
                        body: node.b,
                    },
                )))
            }
            Tag::Sigma => {
                let first = self.eval(node.a, env, depth + 1)?;
                Ok(Rc::new(Val::Sigma(
                    first,
                    Closure {
                        env: env.clone(),
                        body: node.b,
                    },
                )))
            }
            Tag::Lam => Ok(Rc::new(Val::Lam(Closure {
                env: env.clone(),
                body: node.a,
            }))),
            Tag::App => {
                let function = self.eval(node.a, env, depth + 1)?;
                let argument = self.eval(node.b, env, depth + 1)?;
                self.apply(&function, argument, depth + 1)
            }
            Tag::Pair => {
                let first = self.eval(node.a, env, depth + 1)?;
                let second = self.eval(node.b, env, depth + 1)?;
                Ok(Rc::new(Val::Pair(first, second)))
            }
            Tag::Fst => {
                let pair = self.eval(node.a, env, depth + 1)?;
                self.do_fst(&pair, depth + 1)
            }
            Tag::Snd => {
                let pair = self.eval(node.a, env, depth + 1)?;
                self.do_snd(&pair, depth + 1)
            }
            Tag::Suc => {
                let predecessor = self.eval(node.a, env, depth + 1)?;
                Ok(Rc::new(Val::Suc(predecessor)))
            }
            Tag::Ann => self.eval(node.a, env, depth + 1),
            Tag::BoolElim => {
                let at = self.eval(node.d, env, depth + 1)?;
                match &*at {
                    Val::True => self.eval(node.b, env, depth + 1),
                    Val::False => self.eval(node.c, env, depth + 1),
                    Val::Ne(neutral) => {
                        let motive = Closure {
                            env: env.clone(),
                            body: node.a,
                        };
                        let yes = self.eval(node.b, env, depth + 1)?;
                        let no = self.eval(node.c, env, depth + 1)?;
                        let mut spine = neutral.spine.clone();
                        spine.push(Spine::BoolElim { motive, yes, no });
                        Ok(Rc::new(Val::Ne(Neutral {
                            head: neutral.head.clone(),
                            spine,
                            ty: neutral.ty.clone(),
                        })))
                    }
                    _ => {
                        let motive = Closure {
                            env: env.clone(),
                            body: node.a,
                        };
                        let yes = self.eval(node.b, env, depth + 1)?;
                        let no = self.eval(node.c, env, depth + 1)?;
                        Ok(Rc::new(Val::StuckBoolElim {
                            motive,
                            yes,
                            no,
                            scrutinee: at,
                        }))
                    }
                }
            }
            Tag::NatElim => {
                let at = self.eval(node.d, env, depth + 1)?;
                self.eval_nat_elim(node.a, node.b, node.c, env, &at, depth + 1)
            }
            Tag::PathP => {
                let left = self.eval(node.b, env, depth + 1)?;
                let right = self.eval(node.c, env, depth + 1)?;
                Ok(Rc::new(Val::Path(
                    Closure {
                        env: env.clone(),
                        body: node.a,
                    },
                    left,
                    right,
                )))
            }
            Tag::PathLam => Ok(Rc::new(Val::PathLam(Closure {
                env: env.clone(),
                body: node.a,
            }))),
            Tag::PathApp => {
                let path = self.eval(node.a, env, depth + 1)?;
                let dim = self.eval_dim(node.b, env, depth + 1)?;
                self.apply_dim(&path, dim, depth + 1)
            }
            Tag::Comp => self.eval_comp(node.a, node.b, node.c, env, depth + 1),
            Tag::Glue => {
                let face = self.eval_face_env(node.a, env, depth + 1)?;
                let ty = self.eval(node.b, env, depth + 1)?;
                let base = self.eval(node.c, env, depth + 1)?;
                let equiv = self.eval(node.d, env, depth + 1)?;
                let parts = self.split_equiv(&equiv, depth + 1)?;
                let base_constant = !self.mentions_any_dim(node.c, count_dim(env), depth + 1)?;
                Ok(Rc::new(Val::Glue {
                    face,
                    ty,
                    base,
                    fwd: parts.forward,
                    inv: parts.inverse,
                    eta: parts.eta,
                    eps: parts.eps,
                    is_equiv: parts.is_equiv,
                    base_constant,
                }))
            }
            Tag::GlueElem => {
                let face = self.eval_face_env(node.a, env, depth + 1)?;
                let term = self.eval(node.b, env, depth + 1)?;
                let base = self.eval(node.c, env, depth + 1)?;
                Ok(Rc::new(Val::GlueElem { face, term, base }))
            }
            Tag::Unglue => {
                let value = self.eval(node.a, env, depth + 1)?;
                if let Val::GlueElem { base, .. } = &*value {
                    return Ok(base.clone());
                }
                Ok(Rc::new(Val::Unglue(value)))
            }
            Tag::Two => Ok(Rc::new(Val::Two)),
            Tag::Two0 => Ok(Rc::new(Val::Two0)),
            Tag::Two1 => Ok(Rc::new(Val::Two1)),
            Tag::Vertex => {
                let dim = self.eval_dim(node.a, env, depth + 1)?;
                if dim.is_zero() {
                    return Ok(Rc::new(Val::Two0));
                }
                if dim.is_one() {
                    return Ok(Rc::new(Val::Two1));
                }
                Ok(Rc::new(Val::Vertex(dim)))
            }
            Tag::Le => {
                let a = self.eval(node.a, env, depth + 1)?;
                let b = self.eval(node.b, env, depth + 1)?;
                Ok(Rc::new(Val::Le(a, b)))
            }
            Tag::Empty => Ok(Rc::new(Val::Empty)),
            Tag::EmptyElim => {
                let ty = self.eval(node.a, env, depth + 1)?;
                let proof = self.eval(node.b, env, depth + 1)?;
                Ok(Rc::new(Val::EmptyElim(ty, proof)))
            }
            // `Hom(A, x, y)` desugars to the one-dimensional extension type
            // `Ext(1, ∂Δ¹, λi. A, [(i ≤ 0 ↦ x), (1 ≤ i ↦ y)])`.
            Tag::Hom => crate::ext::eval_hom_type(self, id, env, depth + 1),
            Tag::HomLam => Ok(Rc::new(Val::ExtLam {
                arity: 1,
                body: Closure {
                    env: env.clone(),
                    body: node.a,
                },
            })),
            Tag::HomApp => {
                let hom = self.eval(node.a, env, depth + 1)?;
                let dim = self.eval_dim(node.b, env, depth + 1)?;
                self.apply_ext(&hom, None, vec![dim], depth + 1)
            }
            Tag::Ext => crate::ext::eval_ext_type(self, id, env, depth + 1),
            Tag::ExtLam => Ok(Rc::new(Val::ExtLam {
                arity: node.a as u8,
                body: Closure {
                    env: env.clone(),
                    body: node.b,
                },
            })),
            Tag::ExtApp => crate::ext::eval_ext_app(self, id, env, depth + 1),
            Tag::RecOr => crate::recor::eval_rec_or(self, node, env, depth + 1, Sort::Dim),
            Tag::SRecOr => crate::recor::eval_rec_or(self, node, env, depth + 1, Sort::Shape),
            Tag::TExt => crate::text::eval_text_type(self, id, env, depth + 1),
            Tag::TExtLam => Ok(Rc::new(Val::TExtLam {
                arity: node.a as u8,
                body: Closure {
                    env: env.clone(),
                    body: node.b,
                },
            })),
            Tag::TExtApp => crate::text::eval_text_app(self, id, env, depth + 1),
            Tag::TermsNil | Tag::TermsCons => Err(Failure::new(
                Kind::IllTyped,
                "EX.11",
                "a shape argument list is not a term",
            )),
            Tag::TwoElim => {
                let at = self.eval(node.d, env, depth + 1)?;
                match &*at {
                    Val::Two0 => self.eval(node.b, env, depth + 1),
                    Val::Two1 => self.eval(node.c, env, depth + 1),
                    Val::Ne(neutral) => {
                        let motive = Closure {
                            env: env.clone(),
                            body: node.a,
                        };
                        let case0 = self.eval(node.b, env, depth + 1)?;
                        let case1 = self.eval(node.c, env, depth + 1)?;
                        let mut spine = neutral.spine.clone();
                        spine.push(Spine::TwoElim {
                            motive,
                            case0,
                            case1,
                        });
                        Ok(Rc::new(Val::Ne(Neutral {
                            head: neutral.head.clone(),
                            spine,
                            ty: neutral.ty.clone(),
                        })))
                    }
                    _ => Err(Failure::new(
                        Kind::IllTyped,
                        "TY.23",
                        "two-elim on a non-two value",
                    )),
                }
            }
            Tag::D0
            | Tag::D1
            | Tag::DVar
            | Tag::DAnd
            | Tag::DOr
            | Tag::DNot
            | Tag::FaceTop
            | Tag::FaceBot
            | Tag::FaceEq
            | Tag::FaceAnd
            | Tag::FaceOr
            | Tag::FaceNot
            | Tag::WallsEmpty
            | Tag::Wall
            | Tag::TopeLe
            | Tag::TopeTop
            | Tag::TopeBot
            | Tag::TopeAnd
            | Tag::TopeOr
            | Tag::DimsNil
            | Tag::DimsCons => Err(Failure::new(
                Kind::IllTyped,
                "SC.0",
                "dimension, face or tope term used in term position",
            )),
        }
    }

    pub(crate) fn eval_dim(&mut self, id: TermId, env: &Env, depth: u32) -> Result<Dim, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        let node = self.arena.node(id);
        match node.tag {
            Tag::D0 => Ok(Dim::zero()),
            Tag::D1 => Ok(Dim::one()),
            Tag::DVar => env_get_dim(env, node.a).ok_or_else(|| {
                Failure::new(
                    Kind::IllScoped,
                    "SC.1",
                    format!("dimension variable #d{} is unbound", node.a),
                )
            }),
            Tag::DAnd => {
                let a = self.eval_dim(node.a, env, depth + 1)?;
                let b = self.eval_dim(node.b, env, depth + 1)?;
                Ok(a.meet(&b))
            }
            Tag::DOr => {
                let a = self.eval_dim(node.a, env, depth + 1)?;
                let b = self.eval_dim(node.b, env, depth + 1)?;
                Ok(a.join(&b))
            }
            Tag::DNot => {
                let a = self.eval_dim(node.a, env, depth + 1)?;
                Ok(a.neg())
            }
            _ => Err(Failure::new(
                Kind::IllTyped,
                "SC.0",
                "ordinary term used in dimension position",
            )),
        }
    }

    pub(crate) fn eval_nat_elim(
        &mut self,
        motive: TermId,
        zero: TermId,
        step: TermId,
        env: &Env,
        at: &Rc<Val>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**at {
            Val::Zero => self.eval(zero, env, depth + 1),
            Val::Suc(predecessor) => {
                let step_value = self.eval(step, env, depth + 1)?;
                let half = self.apply(&step_value, predecessor.clone(), depth + 1)?;
                let rest = self.eval_nat_elim(motive, zero, step, env, predecessor, depth + 1)?;
                self.apply(&half, rest, depth + 1)
            }
            Val::Ne(neutral) => {
                let motive = Closure {
                    env: env.clone(),
                    body: motive,
                };
                let zero = self.eval(zero, env, depth + 1)?;
                let step = self.eval(step, env, depth + 1)?;
                let mut spine = neutral.spine.clone();
                spine.push(Spine::NatElim { motive, zero, step });
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty: neutral.ty.clone(),
                })))
            }
            _ => Err(Failure::new(
                Kind::IllTyped,
                "TY.14",
                "nat-elim on a non-natural value",
            )),
        }
    }

    pub(crate) fn eval_closure(
        &mut self,
        closure: &Closure,
        argument: Rc<Val>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        let env = env_cons_ord(argument, &closure.env);
        self.eval(closure.body, &env, depth + 1)
    }

    pub(crate) fn eval_closure_dim(
        &mut self,
        closure: &Closure,
        argument: Dim,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        // Concrete endpoints are consed directly: face truth then decides
        // reductions while the body is evaluated. A variable argument is
        // introduced at the closure's own level and substituted afterwards,
        // which keeps level numbering consistent when a closed path is
        // applied at a deeper ambient level.
        if argument.is_zero() || argument.is_one() {
            let env = env_cons_dim(argument, &closure.env);
            return self.eval(closure.body, &env, depth + 1);
        }
        let local_level = count_dim(&closure.env) as usize;
        let local = Dim::var(local_level);
        let env = env_cons_dim(local.clone(), &closure.env);
        let body = self.eval(closure.body, &env, depth + 1)?;
        if argument == local {
            Ok(body)
        } else {
            self.restrict_dim(&body, local_level, &argument, depth + 1)
        }
    }

    pub(crate) fn apply(
        &mut self,
        function: &Rc<Val>,
        argument: Rc<Val>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**function {
            Val::Lam(closure) => self.eval_closure(closure, argument, depth + 1),
            Val::Hit { decl, params } => crate::hit::apply_former(self, *decl, params, argument),
            Val::Ne(neutral) => {
                let ty = match &neutral.ty {
                    Some(ty) => match &**ty {
                        Val::Pi(_, codomain) => {
                            Some(self.eval_closure(codomain, argument.clone(), depth + 1)?)
                        }
                        _ => None,
                    },
                    None => None,
                };
                let mut spine = neutral.spine.clone();
                spine.push(Spine::App {
                    value: argument,
                    ty: None,
                });
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty,
                })))
            }
            Val::FSplit { face, left, right } => {
                let (face, left, right) = (face.clone(), left.clone(), right.clone());
                crate::fsplit::map_branches(self, &face, &left, &right, depth + 1, |ev, side| {
                    ev.apply(side, argument.clone(), depth + 1)
                })
            }
            _ => match crate::fsplit::stuck_head(self, function, depth + 1)? {
                Some(stuck) => self.apply(&stuck, argument, depth + 1),
                None => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.6",
                    "application of a non-function",
                )),
            },
        }
    }

    pub(crate) fn apply_typed(
        &mut self,
        function: &Rc<Val>,
        argument: Rc<Val>,
        argument_type: Rc<Val>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**function {
            Val::Lam(closure) => self.eval_closure(closure, argument, depth + 1),
            Val::Hit { decl, params } => crate::hit::apply_former(self, *decl, params, argument),
            Val::Ne(neutral) => {
                let ty = match &neutral.ty {
                    Some(ty) => match &**ty {
                        Val::Pi(_, codomain) => {
                            Some(self.eval_closure(codomain, argument.clone(), depth + 1)?)
                        }
                        _ => None,
                    },
                    None => None,
                };
                let mut spine = neutral.spine.clone();
                spine.push(Spine::App {
                    value: argument,
                    ty: Some(argument_type),
                });
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty,
                })))
            }
            _ => match crate::fsplit::stuck_head(self, function, depth + 1)? {
                Some(stuck) => self.apply_typed(&stuck, argument, argument_type, depth + 1),
                None => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.6",
                    "application of a non-function",
                )),
            },
        }
    }

    pub(crate) fn apply_dim(
        &mut self,
        path: &Rc<Val>,
        argument: Dim,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**path {
            Val::PathLam(closure) => self.eval_closure_dim(closure, argument, depth + 1),
            Val::Ne(neutral) => {
                if let Some(Val::Path(_, left, right)) = neutral.ty.as_deref() {
                    if argument.is_zero() {
                        return Ok(left.clone());
                    }
                    if argument.is_one() {
                        return Ok(right.clone());
                    }
                }
                let mut spine = neutral.spine.clone();
                spine.push(Spine::PathApp {
                    dim: argument,
                    ty: neutral.ty.clone(),
                });
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty: neutral.ty.clone(),
                })))
            }
            Val::FSplit { face, left, right } => {
                let (face, left, right) = (face.clone(), left.clone(), right.clone());
                crate::fsplit::map_branches(self, &face, &left, &right, depth + 1, |ev, side| {
                    ev.apply_dim(side, argument.clone(), depth + 1)
                })
            }
            _ => match crate::fsplit::stuck_head(self, path, depth + 1)? {
                Some(stuck) => self.apply_dim(&stuck, argument, depth + 1),
                None => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.16",
                    "path application of a non-path",
                )),
            },
        }
    }

    /// Split an equivalence record into its components.
    ///
    /// A four-field equivalence is `(f, (g, (eta, eps)))`; a legacy two-field
    /// isomorphism is `(f, g)`; a paper equivalence is `(f, isEquiv f)`. The
    /// four-field shape is recognised by its nested pairs. Everything else is
    /// kept as the `is_equiv` component: it is applied like a contraction
    /// proof, and a two-field inverse yields a non-pair, which the composition
    /// rule handles directly.
    pub(crate) fn split_equiv(
        &mut self,
        equiv: &Rc<Val>,
        depth: u32,
    ) -> Result<GlueParts, Failure> {
        let forward = self.do_fst(equiv, depth + 1)?;
        let tail = self.do_snd(equiv, depth + 1)?;
        if matches!(&*tail, Val::Pair(..)) {
            let inverse = self.do_fst(&tail, depth + 1)?;
            let rest = self.do_snd(&tail, depth + 1)?;
            if matches!(&*rest, Val::Pair(..)) {
                let eta = self.do_fst(&rest, depth + 1)?;
                let eps = self.do_snd(&rest, depth + 1)?;
                return Ok(GlueParts {
                    forward,
                    inverse: Some(inverse),
                    eta: Some(eta),
                    eps: Some(eps),
                    is_equiv: None,
                });
            }
            return Ok(GlueParts {
                forward,
                inverse: Some(tail),
                eta: None,
                eps: None,
                is_equiv: None,
            });
        }
        Ok(GlueParts {
            forward,
            inverse: None,
            eta: None,
            eps: None,
            is_equiv: Some(tail),
        })
    }

    pub(crate) fn do_fst(&mut self, pair: &Rc<Val>, depth: u32) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**pair {
            Val::Pair(first, _) => Ok(first.clone()),
            Val::Ne(neutral) => {
                let ty = match &neutral.ty {
                    Some(ty) => match &**ty {
                        Val::Sigma(first, _) => Some(first.clone()),
                        _ => None,
                    },
                    None => None,
                };
                let mut spine = neutral.spine.clone();
                spine.push(Spine::Fst);
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty,
                })))
            }
            Val::FSplit { face, left, right } => {
                let (face, left, right) = (face.clone(), left.clone(), right.clone());
                crate::fsplit::map_branches(self, &face, &left, &right, depth + 1, |ev, side| {
                    ev.do_fst(side, depth + 1)
                })
            }
            _ => match crate::fsplit::stuck_head(self, pair, depth + 1)? {
                Some(stuck) => self.do_fst(&stuck, depth + 1),
                None => Err(Failure::new(Kind::IllTyped, "TY.9", "fst of a non-pair")),
            },
        }
    }

    pub(crate) fn do_snd(&mut self, pair: &Rc<Val>, depth: u32) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**pair {
            Val::Pair(_, second) => Ok(second.clone()),
            Val::Ne(neutral) => {
                let ty = match &neutral.ty {
                    Some(ty) => match &**ty {
                        Val::Sigma(_, second) => {
                            let first = self.do_fst(pair, depth + 1)?;
                            Some(self.eval_closure(second, first, depth + 1)?)
                        }
                        _ => None,
                    },
                    None => None,
                };
                let mut spine = neutral.spine.clone();
                spine.push(Spine::Snd);
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty,
                })))
            }
            Val::FSplit { face, left, right } => {
                let (face, left, right) = (face.clone(), left.clone(), right.clone());
                crate::fsplit::map_branches(self, &face, &left, &right, depth + 1, |ev, side| {
                    ev.do_snd(side, depth + 1)
                })
            }
            _ => match crate::fsplit::stuck_head(self, pair, depth + 1)? {
                Some(stuck) => self.do_snd(&stuck, depth + 1),
                None => Err(Failure::new(Kind::IllTyped, "TY.10", "snd of a non-pair")),
            },
        }
    }

    /// Read back a value to a canonical (eta-long) term.
    pub(crate) fn quote(
        &mut self,
        levels: Levels,
        value: &Rc<Val>,
        depth: u32,
    ) -> Result<TermId, Failure> {
        // Constants read back in one step; memoising them only costs (RS.8).
        if matches!(
            **value,
            Val::Univ(_) | Val::Bool | Val::True | Val::False | Val::Nat | Val::Zero
        ) {
            return self.quote_once(levels, value, depth);
        }
        let key = (Rc::as_ptr(value) as usize, levels.ord, levels.dim);
        if let Some((_, done)) = self.quoted.get(&key) {
            return Ok(*done);
        }
        let done = self.quote_once(levels, value, depth)?;
        if self.quoted.len() >= MEMO_CAPACITY {
            self.quoted.clear();
        }
        self.quoted.insert(key, (value.clone(), done));
        Ok(done)
    }

    fn quote_once(
        &mut self,
        levels: Levels,
        value: &Rc<Val>,
        depth: u32,
    ) -> Result<TermId, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**value {
            Val::Univ(k) => Ok(self.arena.univ(*k)),
            Val::FSplit { face, left, right } => {
                let (face, left, right) = (face.clone(), left.clone(), right.clone());
                crate::fsplit::quote(self, levels, &face, &left, &right, depth + 1)
            }
            Val::Bool => Ok(self.arena.bool_ty()),
            Val::True => Ok(self.arena.true_()),
            Val::False => Ok(self.arena.false_()),
            Val::Nat => Ok(self.arena.nat()),
            Val::Zero => Ok(self.arena.zero()),
            Val::Suc(predecessor) => {
                let inner = self.quote(levels, predecessor, depth + 1)?;
                Ok(self.arena.suc(inner))
            }
            Val::Pi(domain, codomain) => {
                let domain_value = domain.clone();
                let domain = self.quote(levels, domain, depth + 1)?;
                let fresh = crate::value::neutral_typed(levels.ord, domain_value);
                let body = self.eval_closure(codomain, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                let body = self.quote(inner, &body, depth + 1)?;
                Ok(self.arena.pi(domain, body))
            }
            Val::Sigma(first, second) => {
                let first_value = first.clone();
                let first = self.quote(levels, first, depth + 1)?;
                let fresh = crate::value::neutral_typed(levels.ord, first_value);
                let body = self.eval_closure(second, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                let body = self.quote(inner, &body, depth + 1)?;
                Ok(self.arena.sigma(first, body))
            }
            Val::Pair(first, second) => {
                let first = self.quote(levels, first, depth + 1)?;
                let second = self.quote(levels, second, depth + 1)?;
                Ok(self.arena.pair(first, second))
            }
            Val::Lam(closure) => {
                let fresh = neutral(levels.ord);
                // The binder's type is unknown at read-back.
                let body = self.eval_closure(closure, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                let body = self.quote(inner, &body, depth + 1)?;
                Ok(self.arena.lam(body))
            }
            Val::Path(family, left, right) => {
                let left = self.quote(levels, left, depth + 1)?;
                let right = self.quote(levels, right, depth + 1)?;
                let fresh = Dim::var(levels.dim as usize);
                let body = self.eval_closure_dim(family, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord, levels.dim + 1);
                let body = self.quote(inner, &body, depth + 1)?;
                Ok(self.arena.path(body, left, right))
            }
            Val::PathLam(closure) => {
                let fresh = Dim::var(levels.dim as usize);
                let body = self.eval_closure_dim(closure, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord, levels.dim + 1);
                let body = self.quote(inner, &body, depth + 1)?;
                Ok(self.arena.path_lam(body))
            }
            Val::Glue {
                face,
                ty,
                base,
                fwd,
                inv,
                eta,
                eps,
                is_equiv,
                ..
            } => {
                let face = self.quote_face(levels, face, depth + 1)?;
                let ty = self.quote(levels, ty, depth + 1)?;
                let base = self.quote(levels, base, depth + 1)?;
                let fwd = self.quote(levels, fwd, depth + 1)?;
                let equiv = if let Some(is_equiv) = is_equiv {
                    let is_equiv = self.quote(levels, is_equiv, depth + 1)?;
                    self.arena.pair(fwd, is_equiv)
                } else {
                    let inv = inv
                        .as_ref()
                        .ok_or_else(|| internal("KN.meta: glue without an inverse"))?;
                    let inv = self.quote(levels, inv, depth + 1)?;
                    match (eta, eps) {
                        (Some(eta), Some(eps)) => {
                            let eta = self.quote(levels, eta, depth + 1)?;
                            let eps = self.quote(levels, eps, depth + 1)?;
                            let homotopies = self.arena.pair(eta, eps);
                            let inverse = self.arena.pair(inv, homotopies);
                            self.arena.pair(fwd, inverse)
                        }
                        _ => self.arena.pair(fwd, inv),
                    }
                };
                Ok(self.arena.glue_type(face, ty, base, equiv))
            }
            Val::GlueElem { face, term, base } => {
                // On a decided face the glue type is the partial type (top) or
                // the base type (bottom), so the element is that component.
                if face.is_bottom() {
                    return self.quote(levels, base, depth + 1);
                }
                if face.is_top() {
                    return self.quote(levels, term, depth + 1);
                }
                let face = self.quote_face(levels, face, depth + 1)?;
                let term = self.quote(levels, term, depth + 1)?;
                let base = self.quote(levels, base, depth + 1)?;
                Ok(self.arena.glue_elem(face, term, base))
            }
            Val::Unglue(value) => {
                let value = self.quote(levels, value, depth + 1)?;
                Ok(self.arena.unglue(value))
            }
            Val::StuckBoolElim {
                motive,
                yes,
                no,
                scrutinee,
            } => {
                let motive = self.quote(levels, &Rc::new(Val::Lam(motive.clone())), depth + 1)?;
                let motive = match self.arena.node(motive).tag {
                    Tag::Lam => self.arena.node(motive).a,
                    _ => motive,
                };
                let yes = self.quote(levels, yes, depth + 1)?;
                let no = self.quote(levels, no, depth + 1)?;
                let scrutinee = self.quote(levels, scrutinee, depth + 1)?;
                Ok(self.arena.bool_elim(motive, yes, no, scrutinee))
            }
            Val::Comp {
                family,
                base,
                walls,
            } => {
                let family = self.quote_closure_dim(levels, family, depth + 1)?;
                let base = self.quote(levels, base, depth + 1)?;
                let mut rest = self.arena.walls_empty();
                for wall in walls.iter().rev() {
                    let face = self.quote_face_closure(levels, &wall.face, depth + 1)?;
                    let term = self.quote_closure_dim(levels, &wall.term, depth + 1)?;
                    rest = self.arena.wall(face, term, rest);
                }
                Ok(self.arena.comp(family, base, rest))
            }
            Val::Two => Ok(self.arena.two()),
            Val::Two0 => Ok(self.arena.two0()),
            Val::Two1 => Ok(self.arena.two1()),
            Val::Vertex(dim) => {
                let dim = self.quote_dim(levels, dim, depth + 1)?;
                Ok(self.arena.vertex(dim))
            }
            Val::Le(a, b) => {
                let a = self.quote(levels, a, depth + 1)?;
                let b = self.quote(levels, b, depth + 1)?;
                Ok(self.arena.le(a, b))
            }
            Val::Empty => Ok(self.arena.empty()),
            Val::EmptyElim(ty, proof) => {
                let ty = self.quote(levels, ty, depth + 1)?;
                let proof = self.quote(levels, proof, depth + 1)?;
                Ok(self.arena.empty_elim(ty, proof))
            }
            Val::Ext { .. } => crate::ext::quote_ext(self, levels, value, depth + 1),
            Val::ExtLam { .. } => crate::ext::quote_ext_lam(self, levels, value, depth + 1),
            Val::RecOr { .. } => crate::recor::quote_rec_or(self, levels, value, depth + 1),
            Val::TExt { .. } => crate::text::quote_text(self, levels, value, depth + 1),
            Val::TExtLam { .. } => crate::text::quote_text_lam(self, levels, value, depth + 1),
            Val::Hit { .. } | Val::Con { .. } | Val::HTrans { .. } | Val::HElim { .. } => {
                crate::hit::quote(self, levels, value, depth + 1)
            }
            Val::Ne(neutral) => self.quote_neutral(levels, neutral, depth + 1),
        }
    }

    fn quote_neutral(
        &mut self,
        levels: Levels,
        neutral: &Neutral,
        depth: u32,
    ) -> Result<TermId, Failure> {
        let mut term = match &neutral.head {
            Head::Var(variable) => {
                let variable = *variable;
                if variable >= levels.ord {
                    return Err(internal("IN.2: neutral level out of range"));
                }
                self.arena.var(levels.ord - 1 - variable)
            }
            Head::Global(index) => self.arena.global(*index),
            Head::Stuck(value) => {
                let value = value.clone();
                self.quote(levels, &value, depth + 1)?
            }
        };
        for spine in &neutral.spine {
            match spine {
                Spine::App {
                    value: argument, ..
                } => {
                    let argument = self.quote(levels, argument, depth + 1)?;
                    term = self.arena.app(term, argument);
                }
                Spine::Fst => term = self.arena.fst(term),
                Spine::Snd => term = self.arena.snd(term),
                Spine::BoolElim { motive, yes, no } => {
                    let motive = self.quote_closure(levels, motive, depth + 1)?;
                    let yes = self.quote(levels, yes, depth + 1)?;
                    let no = self.quote(levels, no, depth + 1)?;
                    term = self.arena.bool_elim(motive, yes, no, term);
                }
                Spine::NatElim { motive, zero, step } => {
                    let motive = self.quote_closure(levels, motive, depth + 1)?;
                    let zero = self.quote(levels, zero, depth + 1)?;
                    let step = self.quote(levels, step, depth + 1)?;
                    term = self.arena.nat_elim(motive, zero, step, term);
                }
                Spine::TwoElim {
                    motive,
                    case0,
                    case1,
                } => {
                    let motive = self.quote_closure(levels, motive, depth + 1)?;
                    let case0 = self.quote(levels, case0, depth + 1)?;
                    let case1 = self.quote(levels, case1, depth + 1)?;
                    term = self.arena.two_elim(motive, case0, case1, term);
                }
                Spine::TExtApp { args } => {
                    let mut list = self.arena.terms_nil();
                    let mut quoted = Vec::with_capacity(args.len());
                    for arg in args {
                        quoted.push(self.quote(levels, arg, depth + 1)?);
                    }
                    for arg in quoted.into_iter().rev() {
                        list = self.arena.terms_cons(arg, list);
                    }
                    term = self.arena.text_app(term, list);
                }
                Spine::ExtApp { dims, .. } => {
                    let dims = crate::ext::quote_dims(self, levels, dims, depth + 1)?;
                    term = self.arena.ext_app(term, dims);
                }
                Spine::PathApp { dim, .. } => {
                    let dim = self.quote_dim(levels, dim, depth + 1)?;
                    term = self.arena.path_app(term, dim);
                }
            }
        }
        Ok(term)
    }

    pub(crate) fn quote_closure(
        &mut self,
        levels: Levels,
        closure: &Closure,
        depth: u32,
    ) -> Result<TermId, Failure> {
        let fresh = neutral(levels.ord);
        let body = self.eval_closure(closure, fresh, depth + 1)?;
        let inner = Levels::new(levels.ord + 1, levels.dim);
        self.quote(inner, &body, depth + 1)
    }

    pub(crate) fn quote_closure_dim(
        &mut self,
        levels: Levels,
        closure: &Closure,
        depth: u32,
    ) -> Result<TermId, Failure> {
        let fresh = Dim::var(levels.dim as usize);
        let body = self.eval_closure_dim(closure, fresh, depth + 1)?;
        let inner = Levels::new(levels.ord, levels.dim + 1);
        self.quote(inner, &body, depth + 1)
    }

    /// Restrict a value by a dimension endpoint `level := end`.
    pub(crate) fn restrict(
        &mut self,
        value: &Rc<Val>,
        level: usize,
        end: bool,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        let target = if end { Dim::one() } else { Dim::zero() };
        self.restrict_dim(value, level, &target, depth)
    }

    /// Substitute a dimension term for a dimension variable in a value.
    ///
    /// This is `do_restrict`: the semantic counterpart of substituting into
    /// the dimension context. Closures only have their captured environments
    /// rewritten, so the cost is linear in the reachable value graph.
    ///
    /// KN.10: the value graph shares subvalues — one intermediate value bound
    /// in an environment is reached through every closure that captured it.
    /// A restriction is a function of the value, the level and the target
    /// only (values are immutable), so each shared subvalue is restricted
    /// once and its result is shared in turn. Without this the walk unfolds
    /// the graph into a tree and every later step works on the copies.
    pub(crate) fn restrict_dim(
        &mut self,
        value: &Rc<Val>,
        level: usize,
        target: &Dim,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        let key = (Rc::as_ptr(value) as usize, level, target.clone());
        if let Some((_, done)) = self.restricted.get(&key) {
            return Ok(done.clone());
        }
        let done = self.restrict_dim_once(value, level, target, depth)?;
        if self.restricted.len() >= MEMO_CAPACITY {
            self.restricted.clear();
        }
        self.restricted.insert(key, (value.clone(), done.clone()));
        Ok(done)
    }

    fn restrict_dim_once(
        &mut self,
        value: &Rc<Val>,
        level: usize,
        target: &Dim,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        let result = match &**value {
            Val::FSplit { face, left, right } => {
                let (face, left, right) = (face.clone(), left.clone(), right.clone());
                return crate::fsplit::restrict(
                    self,
                    &face,
                    &left,
                    &right,
                    level,
                    target,
                    depth + 1,
                );
            }
            Val::Hit { .. } | Val::Con { .. } | Val::HTrans { .. } | Val::HElim { .. } => {
                crate::hit::restrict(self, value, level, target, depth + 1)?
            }
            Val::Univ(_)
            | Val::Bool
            | Val::True
            | Val::False
            | Val::Nat
            | Val::Zero
            | Val::Two
            | Val::Two0
            | Val::Two1
            | Val::Empty => value.clone(),
            Val::Pi(domain, codomain) => Rc::new(Val::Pi(
                self.restrict_dim(domain, level, target, depth + 1)?,
                self.restrict_closure(codomain, level, target, depth + 1)?,
            )),
            Val::Sigma(first, second) => Rc::new(Val::Sigma(
                self.restrict_dim(first, level, target, depth + 1)?,
                self.restrict_closure(second, level, target, depth + 1)?,
            )),
            Val::Lam(closure) => Rc::new(Val::Lam(self.restrict_closure(
                closure,
                level,
                target,
                depth + 1,
            )?)),
            Val::Pair(first, second) => Rc::new(Val::Pair(
                self.restrict_dim(first, level, target, depth + 1)?,
                self.restrict_dim(second, level, target, depth + 1)?,
            )),
            Val::Suc(predecessor) => Rc::new(Val::Suc(self.restrict_dim(
                predecessor,
                level,
                target,
                depth + 1,
            )?)),
            Val::Path(family, left, right) => Rc::new(Val::Path(
                self.restrict_closure(family, level, target, depth + 1)?,
                self.restrict_dim(left, level, target, depth + 1)?,
                self.restrict_dim(right, level, target, depth + 1)?,
            )),
            Val::PathLam(closure) => Rc::new(Val::PathLam(self.restrict_closure(
                closure,
                level,
                target,
                depth + 1,
            )?)),
            Val::Comp { .. } => {
                // A restriction may decide wall faces or the family, so the
                // composition rules run again on the restricted composite (CV.16).
                let stuck = crate::fsplit::restrict_stuck(self, value, level, target, depth + 1)?;
                crate::fsplit::resume(self, &stuck, depth + 1)?
            }
            Val::Glue {
                face,
                ty,
                base,
                fwd,
                inv,
                eta,
                eps,
                is_equiv,
                base_constant,
            } => {
                let face = match face.substitute(level, target) {
                    Some(face) => face,
                    None => {
                        return Err(Failure::new(
                            Kind::Inconclusive,
                            "KN.3",
                            "compound dimension substitution in a glue face",
                        ));
                    }
                };
                Rc::new(Val::Glue {
                    face,
                    ty: self.restrict_dim(ty, level, target, depth + 1)?,
                    base: self.restrict_dim(base, level, target, depth + 1)?,
                    fwd: self.restrict_dim(fwd, level, target, depth + 1)?,
                    inv: match inv {
                        Some(inv) => Some(self.restrict_dim(inv, level, target, depth + 1)?),
                        None => None,
                    },
                    eta: match eta {
                        Some(eta) => Some(self.restrict_dim(eta, level, target, depth + 1)?),
                        None => None,
                    },
                    eps: match eps {
                        Some(eps) => Some(self.restrict_dim(eps, level, target, depth + 1)?),
                        None => None,
                    },
                    is_equiv: match is_equiv {
                        Some(ie) => Some(self.restrict_dim(ie, level, target, depth + 1)?),
                        None => None,
                    },
                    base_constant: *base_constant,
                })
            }
            Val::GlueElem { face, term, base } => {
                let face = match face.substitute(level, target) {
                    Some(face) => face,
                    None => {
                        return Err(Failure::new(
                            Kind::Inconclusive,
                            "KN.3",
                            "compound dimension substitution in a glue element",
                        ));
                    }
                };
                Rc::new(Val::GlueElem {
                    face,
                    term: self.restrict_dim(term, level, target, depth + 1)?,
                    base: self.restrict_dim(base, level, target, depth + 1)?,
                })
            }
            Val::Unglue(inner) => Rc::new(Val::Unglue(self.restrict_dim(
                inner,
                level,
                target,
                depth + 1,
            )?)),
            Val::StuckBoolElim {
                motive,
                yes,
                no,
                scrutinee,
            } => Rc::new(Val::StuckBoolElim {
                motive: self.restrict_closure(motive, level, target, depth + 1)?,
                yes: self.restrict_dim(yes, level, target, depth + 1)?,
                no: self.restrict_dim(no, level, target, depth + 1)?,
                scrutinee: self.restrict_dim(scrutinee, level, target, depth + 1)?,
            }),
            Val::Vertex(dim) => {
                let dim = dim.substitute(level, target);
                if dim.is_zero() {
                    Rc::new(Val::Two0)
                } else if dim.is_one() {
                    Rc::new(Val::Two1)
                } else {
                    Rc::new(Val::Vertex(dim))
                }
            }
            Val::Le(a, b) => Rc::new(Val::Le(
                self.restrict_dim(a, level, target, depth + 1)?,
                self.restrict_dim(b, level, target, depth + 1)?,
            )),
            Val::EmptyElim(ty, proof) => Rc::new(Val::EmptyElim(
                self.restrict_dim(ty, level, target, depth + 1)?,
                self.restrict_dim(proof, level, target, depth + 1)?,
            )),
            Val::Ext { .. } => crate::ext::restrict_ext(self, value, level, target, depth + 1)?,
            Val::RecOr { .. } => {
                crate::recor::restrict_rec_or(self, value, level, target, depth + 1)?
            }
            Val::TExt { .. } | Val::TExtLam { .. } => {
                crate::text::restrict_text(self, value, level, target, depth + 1)?
            }
            Val::ExtLam { arity, body } => Rc::new(Val::ExtLam {
                arity: *arity,
                body: self.restrict_closure(body, level, target, depth + 1)?,
            }),
            Val::Ne(neutral) => {
                let mut spine = Vec::with_capacity(neutral.spine.len());
                for item in &neutral.spine {
                    spine.push(match item {
                        Spine::App { value, ty } => Spine::App {
                            value: self.restrict_dim(value, level, target, depth + 1)?,
                            ty: match ty {
                                Some(ty) => {
                                    Some(self.restrict_dim(ty, level, target, depth + 1)?)
                                }
                                None => None,
                            },
                        },
                        Spine::Fst => Spine::Fst,
                        Spine::Snd => Spine::Snd,
                        Spine::BoolElim { motive, yes, no } => Spine::BoolElim {
                            motive: self.restrict_closure(motive, level, target, depth + 1)?,
                            yes: self.restrict_dim(yes, level, target, depth + 1)?,
                            no: self.restrict_dim(no, level, target, depth + 1)?,
                        },
                        Spine::NatElim { motive, zero, step } => Spine::NatElim {
                            motive: self.restrict_closure(motive, level, target, depth + 1)?,
                            zero: self.restrict_dim(zero, level, target, depth + 1)?,
                            step: self.restrict_dim(step, level, target, depth + 1)?,
                        },
                        // The recorded subject type is restricted with the
                        // value: its endpoints may mention the dimension.
                        Spine::PathApp { dim, ty } => Spine::PathApp {
                            dim: dim.substitute(level, target),
                            ty: match ty {
                                Some(ty) => {
                                    Some(self.restrict_dim(ty, level, target, depth + 1)?)
                                }
                                None => None,
                            },
                        },
                        Spine::TwoElim {
                            motive,
                            case0,
                            case1,
                        } => Spine::TwoElim {
                            motive: self.restrict_closure(motive, level, target, depth + 1)?,
                            case0: self.restrict_dim(case0, level, target, depth + 1)?,
                            case1: self.restrict_dim(case1, level, target, depth + 1)?,
                        },
                        Spine::TExtApp { args } => {
                            let mut kept = Vec::with_capacity(args.len());
                            for arg in args {
                                kept.push(self.restrict_dim(arg, level, target, depth + 1)?);
                            }
                            Spine::TExtApp { args: kept }
                        }
                        Spine::ExtApp { dims, ty } => Spine::ExtApp {
                            dims: dims
                                .iter()
                                .map(|dim| dim.substitute(level, target))
                                .collect(),
                            ty: match ty {
                                Some(ty) => {
                                    Some(self.restrict_dim(ty, level, target, depth + 1)?)
                                }
                                None => None,
                            },
                        },
                    });
                }
                let ty = match &neutral.ty {
                    Some(ty) => Some(self.restrict_dim(ty, level, target, depth + 1)?),
                    None => None,
                };
                // A stuck composite at the head is restricted too; when it now
                // computes, the spine is replayed on the result (CV.16). The
                // natural-number and `2` eliminators fall back to the head, so
                // a spine with them keeps the restricted head neutral.
                let head = match &neutral.head {
                    Head::Stuck(stuck) => Head::Stuck(crate::fsplit::restrict_stuck(
                        self,
                        stuck,
                        level,
                        target,
                        depth + 1,
                    )?),
                    other => other.clone(),
                };
                if let Head::Stuck(stuck) = &head
                    && !spine
                        .iter()
                        .any(|entry| matches!(entry, Spine::NatElim { .. } | Spine::TwoElim { .. }))
                {
                    // Any stuck form may compute once restricted (CV.16, HIT.4);
                    // the spine is replayed on whatever it became.
                    let resumed = crate::fsplit::resume(self, stuck, depth + 1)?;
                    return self.replay_spine(head.clone(), Some(resumed), None, spine, depth + 1);
                }
                // Replay the restricted spine: an application that has become
                // an endpoint now computes, and the entries after it are applied
                // to the result.
                self.replay_spine(head, None, ty, spine, depth + 1)?
            }
        };
        Ok(result)
    }

    /// Apply a neutral to shape arguments, keeping its type as the shape type.
    fn apply_text_entry(
        &mut self,
        current: &Rc<Val>,
        args: Vec<Rc<Val>>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        crate::text::apply_text(self, current, args, depth)
    }

    /// Rebuild a neutral whose spine was rewritten by a restriction.
    ///
    /// Dimension applications that became endpoints compute, and the entries
    /// after them are applied to the resulting value. This is a normalisation:
    /// it only loses neutrality, never soundness.
    fn replay_spine(
        &mut self,
        head: Head,
        start: Option<Rc<Val>>,
        ty: Option<Rc<Val>>,
        entries: Vec<Spine>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        let mut current = match start {
            Some(start) => start,
            None => Rc::new(Val::Ne(Neutral {
                head: head.clone(),
                spine: Vec::new(),
                ty,
            })),
        };
        for entry in entries {
            current = match entry {
                Spine::App { value, .. } => self.apply(&current, value, depth + 1)?,
                Spine::Fst => self.do_fst(&current, depth + 1)?,
                Spine::Snd => self.do_snd(&current, depth + 1)?,
                Spine::PathApp { dim, ty } => {
                    // The entry records the path type of its subject; an
                    // endpoint reached by restriction is the recorded endpoint.
                    if let Some(ty) = ty.as_ref()
                        && let Val::Path(_, left, right) = &**ty
                    {
                        if dim.is_zero() {
                            left.clone()
                        } else if dim.is_one() {
                            right.clone()
                        } else {
                            // Keep the recorded path type on the subject, so a
                            // later restriction still reaches its endpoints.
                            let subject = match &*current {
                                Val::Ne(neutral) => Rc::new(Val::Ne(Neutral {
                                    head: neutral.head.clone(),
                                    spine: neutral.spine.clone(),
                                    ty: Some(ty.clone()),
                                })),
                                _ => current.clone(),
                            };
                            self.apply_dim(&subject, dim, depth + 1)?
                        }
                    } else {
                        self.apply_dim(&current, dim, depth + 1)?
                    }
                }
                Spine::ExtApp { dims, ty } => {
                    self.apply_ext(&current, ty.as_ref(), dims, depth + 1)?
                }
                Spine::TExtApp { args } => self.apply_text_entry(&current, args, depth + 1)?,
                Spine::BoolElim { motive, yes, no } => match &*current {
                    Val::Ne(neutral) => {
                        let mut spine = neutral.spine.clone();
                        spine.push(Spine::BoolElim { motive, yes, no });
                        Rc::new(Val::Ne(Neutral {
                            head: neutral.head.clone(),
                            spine,
                            ty: neutral.ty.clone(),
                        }))
                    }
                    Val::True => yes.clone(),
                    Val::False => no.clone(),
                    _ => Rc::new(Val::StuckBoolElim {
                        motive,
                        yes,
                        no,
                        scrutinee: current.clone(),
                    }),
                },
                Spine::NatElim { motive, zero, step } => {
                    match &*current {
                        Val::Ne(neutral) => {
                            let mut spine = neutral.spine.clone();
                            spine.push(Spine::NatElim { motive, zero, step });
                            Rc::new(Val::Ne(Neutral {
                                head: neutral.head.clone(),
                                spine,
                                ty: neutral.ty.clone(),
                            }))
                        }
                        _ => {
                            // A natural value in the spine: recompute. The
                            // evaluator does this by term, so keep it neutral
                            // rather than losing the motive.
                            Rc::new(Val::Ne(Neutral {
                                head: head.clone(),
                                spine: vec![Spine::NatElim { motive, zero, step }],
                                ty: None,
                            }))
                        }
                    }
                }
                Spine::TwoElim {
                    motive,
                    case0,
                    case1,
                } => match &*current {
                    Val::Ne(neutral) => {
                        let mut spine = neutral.spine.clone();
                        spine.push(Spine::TwoElim {
                            motive,
                            case0,
                            case1,
                        });
                        Rc::new(Val::Ne(Neutral {
                            head: neutral.head.clone(),
                            spine,
                            ty: neutral.ty.clone(),
                        }))
                    }
                    Val::Two0 => case0.clone(),
                    Val::Two1 => case1.clone(),
                    _ => {
                        // Not a `2` value: keep the elimination stuck.
                        Rc::new(Val::Ne(Neutral {
                            head: head.clone(),
                            spine: vec![Spine::TwoElim {
                                motive,
                                case0,
                                case1,
                            }],
                            ty: None,
                        }))
                    }
                },
            };
        }
        Ok(current)
    }

    pub(crate) fn restrict_closure(
        &mut self,
        closure: &Closure,
        level: usize,
        target: &Dim,
        depth: u32,
    ) -> Result<Closure, Failure> {
        Ok(Closure {
            env: self.restrict_env(&closure.env, level, target, depth + 1)?,
            body: closure.body,
        })
    }

    pub(crate) fn restrict_env(
        &mut self,
        env: &Env,
        level: usize,
        target: &Dim,
        depth: u32,
    ) -> Result<Env, Failure> {
        match env {
            None => Ok(None),
            Some(node) => {
                let head = match &node.head {
                    EnvEntry::Ordinary(value) => {
                        EnvEntry::Ordinary(self.restrict_dim(value, level, target, depth + 1)?)
                    }
                    EnvEntry::Dimension(dim) => EnvEntry::Dimension(dim.substitute(level, target)),
                };
                let tail = self.restrict_env(&node.tail, level, target, depth + 1)?;
                Ok(Some(Rc::new(EnvNode { head, tail })))
            }
        }
    }

    /// Compare two values only under the assumption of a face.
    ///
    /// Every branch of the face is a conjunction of cube endpoints; the
    /// values are restricted by each branch and compared there. A bottom face
    /// makes the comparison vacuous. Directed order faces are not supported.
    pub(crate) fn conv_under_face(
        &mut self,
        levels: Levels,
        face: &Face,
        ty: &Rc<Val>,
        a: &Rc<Val>,
        b: &Rc<Val>,
        depth: u32,
    ) -> Result<bool, Failure> {
        if face.is_top() {
            return self.conv(levels, ty, a, b, depth + 1);
        }
        if face.is_bottom() {
            return Ok(true);
        }
        if face.has_order() {
            return Err(Failure::new(
                Kind::Inconclusive,
                "KN.3",
                "face-restricted conversion over an order atom",
            ));
        }
        for assignment in face.branch_assignments() {
            let mut ty = ty.clone();
            let mut a = a.clone();
            let mut b = b.clone();
            for (level, end) in assignment {
                ty = self.restrict(&ty, level, end, depth + 1)?;
                a = self.restrict(&a, level, end, depth + 1)?;
                b = self.restrict(&b, level, end, depth + 1)?;
            }
            if !self.conv(levels, &ty, &a, &b, depth + 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn eval_comp(
        &mut self,
        family: TermId,
        base: TermId,
        walls: TermId,
        env: &Env,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        let base_value = self.eval(base, env, depth + 1)?;
        let mut wall_values = Vec::new();
        let mut cursor = walls;
        loop {
            let node = self.arena.node(cursor);
            match node.tag {
                Tag::WallsEmpty => break,
                Tag::Wall => {
                    wall_values.push(WallVal {
                        face: Closure {
                            env: env.clone(),
                            body: node.a,
                        },
                        term: Closure {
                            env: env.clone(),
                            body: node.b,
                        },
                    });
                    cursor = node.c;
                }
                _ => {
                    return Err(Failure::new(Kind::IllTyped, "KN.2", "malformed wall list"));
                }
            }
        }
        // A wall whose face is the whole cube at the top endpoint determines
        // the composite there. The face is evaluated semantically because it
        // may mention dimensions that the ambient environment has fixed.
        for wall in &wall_values {
            let face = self.eval_face_closure(&wall.face, Dim::one(), depth + 1)?;
            if face.is_top() {
                let env = env_cons_dim(Dim::one(), &wall.term.env);
                return self.eval(wall.term.body, &env, depth + 1);
            }
        }
        // A wall whose face is empty for every value of the composition
        // dimension contributes nothing; dropping it keeps the composite
        // comparable with its total forms.
        let level = count_dim(env) as usize;
        let mut active = Vec::with_capacity(wall_values.len());
        for wall in wall_values {
            let face = self.eval_face_closure(&wall.face, Dim::var(level), depth + 1)?;
            if !face.is_bottom() {
                active.push(wall);
            }
        }
        let wall_values = active;

        // Dependent functions with a domain independent of the composition
        // dimension (CCHM §4):
        //
        //   comp^i (Π x:A. B) [φ ↦ u] a0
        //     = λ x. comp^i B(i, x) [φ ↦ u(i) x] (a0 x)
        //
        // The generated term is elaborated in the ambient context and then
        // evaluated, so the result is a genuine lambda value.
        let family_tag = self.arena.node(family).tag;
        let family_first = self.arena.node(family).a;
        let family_second = self.arena.node(family).b;

        // Universe composition (CCHM §6):
        //
        //   comp^i U [φ ↦ E] A0 = Glue [φ ↦ (E(1), pathToEquiv (λi. E(1-i)))] A0
        //
        // The Glue record carries the paper equivalence built by the
        // meta-level `pathToEquiv`, so later compositions can use its
        // contraction.
        // Extension composition (KN.9): pointwise, in its own module.
        if family_tag == Tag::Ext
            && let Some(value) = crate::recor::ext_comp(self, family, base, walls, env, depth + 1)?
        {
            return Ok(value);
        }

        // Shape composition (EX.11): pointwise in the shape variables.
        if family_tag == Tag::TExt
            && let Some(value) = crate::text::text_comp(self, family, base, walls, env, depth + 1)?
        {
            return Ok(value);
        }

        if family_tag == Tag::Univ {
            // Composition in the universe (CCHM §7.1):
            //
            //   comp^i U [phi |-> E] A0
            //     = Glue [phi |-> (E(i1), pathToEquiv (lambda i. E(1-i)))] A0
            //
            // The system is a family of types `E` on the face `phi`. Our glue
            // formation takes one face and one total type, so a system with
            // several walls folds its faces with `or` and its types and
            // equivalences with the system split of GL.3; they are only ever
            // consulted on the face. Wall faces that mention the composition
            // dimension are rejected by the checker (TY.25) and stay stuck here.
            let stuck = || {
                Rc::new(Val::Comp {
                    family: Closure {
                        env: env.clone(),
                        body: family,
                    },
                    base: base_value.clone(),
                    walls: wall_values.clone(),
                })
            };
            if wall_values.is_empty() {
                // A constant universe family composes to the base.
                return Ok(base_value);
            }
            if self.mentions_dim(family, 0, 0, depth + 1)? {
                return Ok(stuck());
            }
            return match crate::fsplit::universe_composition(
                self,
                family,
                &wall_values,
                base,
                env,
                depth + 1,
            )? {
                Some(value) => Ok(value),
                None => Ok(stuck()),
            };
        }
        if family_tag == Tag::Pi {
            let domain = family_first;
            let codomain = family_second;
            let binder = self.arena.var(0);
            if !self.mentions_dim(domain, 0, 0, depth + 1)? {
                let base = self.arena.shift(base, 0, 1, depth + 1)?;
                let body_base = self.arena.app(base, binder);
                let mut rest = self.arena.walls_empty();
                for wall in wall_values.iter().rev() {
                    let face = self.arena.shift(wall.face.body, 0, 1, depth + 1)?;
                    let term = self.arena.shift(wall.term.body, 0, 1, depth + 1)?;
                    let term = self.arena.app(term, binder);
                    rest = self.arena.wall(face, term, rest);
                }
                let body = self.arena.comp(codomain, body_base, rest);
                let term = self.arena.lam(body);
                return self.eval(term, env, depth + 1);
            }

            // Dependent domain (CCHM §4.5): fill the reversed domain line to
            // get `v(i)` with `v(1) = x`, then compose the codomain along it.
            //
            //   v     = fill^i A(i/1-i) [] x,  v(i) = w(i/1-i)
            //   comp  = λx. comp^i B(x/v(i)) [φ ↦ u(i) v(i)] (u0 v(i0))
            //
            // In De Morgan form the family of `v` is A(i ∨ ¬j), the base is
            // x, and the wall at i = 1 is x.
            let domain = self.arena.shift(domain, 0, 1, depth + 1)?;
            let outer = self.arena.dvar(0);
            let inner = self.arena.dvar(1);
            let not_inner = self.arena.dnot(outer);
            let height = self.arena.dor(inner, not_inner);
            let domain_at = self.arena.subst_dim(domain, 0, height, depth + 1)?;
            let wall_face = self.arena.face_eq(1, 1);
            let wall_rest = self.arena.walls_empty();
            let wall = self.arena.wall(wall_face, binder, wall_rest);
            let line = self.arena.comp(domain_at, binder, wall);

            let reverse_domain = self.arena.subst_dim(domain, 0, not_inner, depth + 1)?;
            let reverse_walls = self.arena.walls_empty();
            let reverse = self.arena.comp(reverse_domain, binder, reverse_walls);

            let family = self.arena.instantiate_top(codomain, line, depth + 1)?;
            let base = self.arena.shift(base, 0, 1, depth + 1)?;
            let body_base = self.arena.app(base, reverse);
            let mut rest = self.arena.walls_empty();
            for wall in wall_values.iter().rev() {
                let face = wall.face.body;
                let term = self.arena.shift(wall.term.body, 0, 1, depth + 1)?;
                let term = self.arena.app(term, line);
                rest = self.arena.wall(face, term, rest);
            }
            let body = self.arena.comp(family, body_base, rest);
            let term = self.arena.lam(body);
            return self.eval(term, env, depth + 1);
        }

        // Dependent pairs with a first component independent of the
        // composition dimension (CCHM §4). The first projection composes on
        // its own; the second composes along the line traced by the first.
        if family_tag == Tag::Sigma {
            let first_type = family_first;
            let second_type = family_second;
            if !self.mentions_dim(first_type, 0, 0, depth + 1)? {
                let first_base = self.arena.fst(base);
                let second_base = self.arena.snd(base);
                let mut first_walls = self.arena.walls_empty();
                let mut second_walls = self.arena.walls_empty();
                for wall in wall_values.iter().rev() {
                    let face = wall.face.body;
                    let term = wall.term.body;
                    let left = self.arena.fst(term);
                    let right = self.arena.snd(term);
                    first_walls = self.arena.wall(face, left, first_walls);
                    second_walls = self.arena.wall(face, right, second_walls);
                }
                let first = self.arena.comp(first_type, first_base, first_walls);
                let first_under = self.arena.shift_dim(first, 0, 1, depth + 1)?;
                let second_type =
                    self.arena
                        .instantiate_top(second_type, first_under, depth + 1)?;
                let second = self.arena.comp(second_type, second_base, second_walls);
                let term = self.arena.pair(first, second);
                return self.eval(term, env, depth + 1);
            }

            // Dependent first component (CCHM §4.5): fill the first
            // projection, use the filling to instantiate the second type, and
            // compose both projections separately.
            let outer_dim = self.arena.dvar(1);
            let inner_dim = self.arena.dvar(0);
            let height = self.arena.dand(outer_dim, inner_dim);
            let first_type_at = self.arena.subst_dim(first_type, 0, height, depth + 1)?;
            let first_value = self.arena.fst(base);
            let first_under = self.arena.shift_dim(first_value, 0, 1, depth + 1)?;
            let mut fill_walls = self.arena.walls_empty();
            let mut first_walls = self.arena.walls_empty();
            let mut second_walls = self.arena.walls_empty();
            for wall in wall_values.iter().rev() {
                let face = self.arena.shift_dim(wall.face.body, 0, 1, depth + 1)?;
                let left = self.arena.fst(wall.term.body);
                let right = self.arena.snd(wall.term.body);
                let left_under = self.arena.shift_dim(left, 0, 1, depth + 1)?;
                fill_walls = self.arena.wall(face, left_under, fill_walls);
                first_walls = self.arena.wall(wall.face.body, left, first_walls);
                second_walls = self.arena.wall(wall.face.body, right, second_walls);
            }
            let zero_face = self.arena.face_eq(1, 0);
            fill_walls = self.arena.wall(zero_face, first_under, fill_walls);
            let fill = self.arena.comp(first_type_at, first_under, fill_walls);
            let first = self.arena.comp(first_type, first_value, first_walls);
            let second_type = self.arena.instantiate_top(second_type, fill, depth + 1)?;
            let second_value = self.arena.snd(base);
            let second = self.arena.comp(second_type, second_value, second_walls);
            let term = self.arena.pair(first, second);
            return self.eval(term, env, depth + 1);
        }

        // Path composition (CCHM §4): compose pointwise, adding the two
        // endpoint walls of the path. The path binder moves inside the
        // composition binder, so dimension levels 0 and 1 are swapped.
        if family_tag == Tag::PathP {
            let path_family = family_first;
            let left = self.arena.node(family).b;
            let right = self.arena.node(family).c;
            let path_family = self.arena.swap_dim01(path_family, 0, depth + 1)?;
            let base = self.arena.shift_dim(base, 0, 1, depth + 1)?;
            let path_dim = self.arena.dvar(0);
            let body_base = self.arena.path_app(base, path_dim);
            let mut rest = self.arena.walls_empty();
            for wall in wall_values.iter().rev() {
                let face = self.arena.shift_dim(wall.face.body, 1, 1, depth + 1)?;
                let term = self.arena.shift_dim(wall.term.body, 1, 1, depth + 1)?;
                let path_dim = self.arena.dvar(1);
                let term = self.arena.path_app(term, path_dim);
                rest = self.arena.wall(face, term, rest);
            }
            let left = self.arena.shift_dim(left, 1, 1, depth + 1)?;
            let face = self.arena.face_eq(1, 0);
            rest = self.arena.wall(face, left, rest);
            let right = self.arena.shift_dim(right, 1, 1, depth + 1)?;
            let face = self.arena.face_eq(1, 1);
            rest = self.arena.wall(face, right, rest);
            let body = self.arena.comp(path_family, body_base, rest);
            let term = self.arena.path_lam(body);
            return self.eval(term, env, depth + 1);
        }

        // Glue composition (CCHM §6) in the constant-base, wall-free case.
        //
        // For `family = Glue [i=end ↦ (T,e)] B` with `B` independent of the
        // composition dimension and no walls, the composite is the base
        // element mapped across the equivalence: `fwd` at `i=0`, `inv` at
        // `i=1`. This is the rule that makes transport along `ua` compute.
        let family_value = self.eval_closure_dim(
            &Closure {
                env: env.clone(),
                body: family,
            },
            Dim::var(level),
            depth + 1,
        )?;
        // HIT families (CHM 2018): a constant family composes to the formal
        // hcomp at the end; a varying one is transport followed by hcomp.
        if let Val::Hit { decl, .. } = &*family_value
            && self.mentions_dim(family, 0, 0, depth + 1)?
        {
            return crate::hit::comp(
                self,
                *decl,
                family,
                &base_value,
                &wall_values,
                env,
                depth + 1,
            );
        }
        // Discrete Bool: a composition whose base and every active wall are
        // the same constructor is that constructor (CCHM §4.5). When no wall
        // is active the composite is total and is the base, whatever its
        // shape: Bool is a set, so its composition is the identity on total
        // elements.
        if matches!(&*family_value, Val::Bool | Val::Nat) {
            let base_constructor = match &*base_value {
                Val::True => Some(true),
                Val::False => Some(false),
                _ => None,
            };
            let mut active = false;
            let mut consistent = base_constructor.is_some();
            // A composite in a set is its base whenever every active wall
            // already reaches the base at `i = 1`: Bool and Nat are discrete,
            // so a path that ends where it starts is that point (CV.15). This
            // covers neutral bases, which the constructor comparison above
            // cannot; it is what lets two walls of a system be compared where
            // both faces hold.
            let levels = Levels::new(count_ord(env), level as u32);
            let mut agrees_with_base = true;
            for wall in &wall_values {
                let face = self.eval_face_closure(&wall.face, Dim::var(level), depth + 1)?;
                if face.is_bottom() {
                    continue;
                }
                active = true;
                let at_one = self
                    .eval_closure_dim(&wall.term, Dim::one(), depth + 1)
                    .ok();
                let agrees = match &at_one {
                    Some(term) => self.compare_values(levels, term, &base_value, depth + 1)?,
                    None => false,
                };
                agrees_with_base = agrees_with_base && agrees;
                let Some(base_constructor) = base_constructor else {
                    consistent = false;
                    continue;
                };
                let term = match self.eval_closure_dim(&wall.term, Dim::var(level), depth + 1) {
                    Ok(term) => term,
                    // A wall of a partial system can mention operations that
                    // are only typed on its face. Losing the reduction is
                    // sound, so an ill-typed wall leaves the composite stuck.
                    Err(failure) => match failure.kind() {
                        Kind::ResourceLimit | Kind::InternalFault => return Err(failure),
                        _ => {
                            consistent = false;
                            break;
                        }
                    },
                };
                let matches = matches!(
                    (&*term, base_constructor),
                    (Val::True, true) | (Val::False, false)
                );
                if !matches {
                    consistent = false;
                    break;
                }
            }
            if !active || consistent || agrees_with_base {
                return Ok(base_value);
            }
        }

        // General composition for a paper-style glue family (CCHM Appendix A).
        // The composite is built as a core term and evaluated here; the
        // results only rely on the contraction of the recorded equivalence.
        if let (
            Tag::Glue,
            Val::Glue {
                face: glue_face,
                is_equiv: Some(_),
                ..
            },
        ) = (family_tag, &*family_value)
        {
            let level = count_dim(env) as usize;
            let face_closure = Closure {
                env: env.clone(),
                body: self.arena.node(family).a,
            };
            let face_at_zero = self.eval_face_closure(&face_closure, Dim::zero(), depth + 1)?;
            let delta = if glue_face.is_bottom() {
                None
            } else {
                let quantified = glue_face.forall_cube(level)?;
                if quantified.is_bottom() {
                    None
                } else {
                    let levels = Levels::new(count_ord(env), level as u32);
                    Some(self.quote_face(levels, &quantified, depth + 1)?)
                }
            };
            let mut raw_walls = Vec::with_capacity(wall_values.len());
            let mut cursor = walls;
            loop {
                let wall = self.arena.node(cursor);
                match wall.tag {
                    Tag::WallsEmpty => break,
                    Tag::Wall => {
                        raw_walls.push((wall.a, wall.b));
                        cursor = wall.c;
                    }
                    _ => {
                        return Err(Failure::new(Kind::IllTyped, "KN.2", "malformed wall list"));
                    }
                }
            }
            let mut wall_faces = Vec::with_capacity(raw_walls.len());
            for wall in wall_values.iter() {
                wall_faces.push(self.eval_face_closure(&wall.face, Dim::var(level), depth + 1)?);
            }
            let input = crate::kan::GlueCompInput {
                family,
                base,
                walls: raw_walls,
                wall_faces,
                glue_face: glue_face.clone(),
                glue_face_at_zero: if face_at_zero.is_bottom() {
                    None
                } else {
                    Some(face_at_zero)
                },
                delta,
            };
            let composite = crate::kan::glue_composition(self.arena, &input)?;
            // The partial elements fed to the algorithm are only typed on
            // their faces; an untyped evaluator may hit an ill-typed
            // application there. Losing the reduction is always sound, so
            // fall back to the stuck composite in that case.
            // The partial elements fed to the algorithm are only typed on
            // their faces; an untyped evaluator may hit an ill-typed
            // application there. Losing the reduction is always sound, so
            // fall back to the stuck composite in that case.
            match self.eval(composite, env, depth + 1) {
                Ok(composite) => return Ok(composite),
                Err(failure) => match failure.kind() {
                    Kind::ResourceLimit | Kind::InternalFault => return Err(failure),
                    _ => {}
                },
            }
        }
        if wall_values.is_empty() {
            // A family that evaluates to a dimension-independent small type is
            // constant, even when its syntax still mentions the variable.
            if Self::is_constant_small(&family_value) {
                return Ok(base_value);
            }
            if let Val::Glue {
                face,
                fwd,
                inv,
                is_equiv,
                base_constant,
                ..
            } = &*family_value
                && std::env::var_os("HYP_NO_UABETA").is_none()
            {
                let endpoint = face.as_endpoint().and_then(|(face_level, end)| {
                    if face_level == level && *base_constant {
                        Some(end)
                    } else {
                        None
                    }
                });
                if let Some(end) = endpoint {
                    let image = if !end {
                        let map = self.restrict(fwd, level, end, depth + 1)?;
                        self.apply(&map, base_value.clone(), depth + 1)?
                    } else if let Some(inv) = inv {
                        let map = self.restrict(inv, level, end, depth + 1)?;
                        self.apply(&map, base_value.clone(), depth + 1)?
                    } else if let Some(proof) = is_equiv {
                        // `isEquiv`-style proof, or a legacy two-field inverse.
                        let proof = self.restrict(proof, level, end, depth + 1)?;
                        let applied = self.apply(&proof, base_value.clone(), depth + 1)?;
                        if matches!(&*applied, Val::Pair(..)) {
                            let center = self.do_fst(&applied, depth + 1)?;
                            self.do_fst(&center, depth + 1)?
                        } else {
                            applied
                        }
                    } else {
                        return Ok(Rc::new(Val::Comp {
                            family: Closure {
                                env: env.clone(),
                                body: family,
                            },
                            base: base_value,
                            walls: wall_values,
                        }));
                    };
                    return Ok(image);
                }
            }
        }

        Ok(Rc::new(Val::Comp {
            family: Closure {
                env: env.clone(),
                body: family,
            },
            base: base_value,
            walls: wall_values,
        }))
    }

    /// Whether a term mentions any of the ambient dimension variables.
    pub(crate) fn mentions_any_dim(
        &mut self,
        id: TermId,
        levels: u32,
        depth: u32,
    ) -> Result<bool, Failure> {
        for level in 0..levels {
            if self.mentions_dim(id, level, 0, depth + 1)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Types whose semantics cannot depend on a dimension variable here.
    fn is_constant_small(value: &Rc<Val>) -> bool {
        matches!(&**value, Val::Bool | Val::Nat | Val::Univ(_))
    }

    pub(crate) fn mentions_dim(
        &mut self,
        id: TermId,
        index: u32,
        binder: u32,
        depth: u32,
    ) -> Result<bool, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        let node = self.arena.node(id);
        match node.tag {
            Tag::DVar => Ok(node.a == index + binder),
            Tag::PathP => Ok(self.mentions_dim(node.a, index, binder + 1, depth + 1)?
                || self.mentions_dim(node.b, index, binder, depth + 1)?
                || self.mentions_dim(node.c, index, binder, depth + 1)?),
            Tag::PathLam => self.mentions_dim(node.a, index, binder + 1, depth + 1),
            Tag::HTrans | Tag::HParam => {
                Ok(self.mentions_dim(node.a, index, binder + 1, depth + 1)?
                    || self.mentions_dim(node.b, index, binder, depth + 1)?
                    || (node.tag == Tag::HTrans
                        && self.mentions_dim(node.c, index, binder, depth + 1)?))
            }
            Tag::Comp => Ok(self.mentions_dim(node.a, index, binder + 1, depth + 1)?
                || self.mentions_dim(node.b, index, binder, depth + 1)?
                || self.mentions_dim(node.c, index, binder + 1, depth + 1)?),
            Tag::Wall => Ok(self.mentions_dim(node.a, index, binder + 1, depth + 1)?
                || self.mentions_dim(node.b, index, binder + 1, depth + 1)?
                || self.mentions_dim(node.c, index, binder, depth + 1)?),
            Tag::Ext => {
                let inner = binder + node.a;
                Ok(self.mentions_dim(node.b, index, inner, depth + 1)?
                    || self.mentions_dim(node.c, index, inner, depth + 1)?
                    || self.mentions_dim(node.d, index, inner, depth + 1)?)
            }
            Tag::ExtLam => self.mentions_dim(node.b, index, binder + node.a, depth + 1),
            _ => {
                let arity = node.tag.arity();
                for slot in 0..arity {
                    if node.tag.is_child(slot) {
                        let child = match slot {
                            0 => node.a,
                            1 => node.b,
                            2 => node.c,
                            _ => node.d,
                        };
                        if self.mentions_dim(child, index, binder, depth + 1)? {
                            return Ok(true);
                        }
                    }
                }
                Ok(false)
            }
        }
    }

    pub(crate) fn eval_face_closure(
        &mut self,
        closure: &Closure,
        dim: Dim,
        depth: u32,
    ) -> Result<Face, Failure> {
        let env = env_cons_dim(dim, &closure.env);
        self.eval_face_env(closure.body, &env, depth + 1)
    }

    pub(crate) fn eval_face_env(
        &mut self,
        id: TermId,
        env: &Env,
        depth: u32,
    ) -> Result<Face, Failure> {
        let dims = dim_bound(env);
        let formula = self.face_formula(id, env, dims, depth + 1)?;
        let mut solver = Solver::new(1_000_000);
        solver.compile(&formula, dims as usize, 0)
    }

    fn face_formula(
        &mut self,
        id: TermId,
        env: &Env,
        dims: u32,
        depth: u32,
    ) -> Result<Formula, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        let node = self.arena.node(id);
        match node.tag {
            Tag::FaceTop => Ok(Formula::Top),
            Tag::FaceBot => Ok(Formula::Bottom),
            Tag::FaceEq => {
                let value = env_get_dim(env, node.a).ok_or_else(|| {
                    Failure::new(
                        Kind::IllScoped,
                        "SC.1",
                        format!("dimension variable #d{} is unbound", node.a),
                    )
                })?;
                let end = node.b != 0;
                match value.as_var() {
                    Some(level) => {
                        if (level as u32) < dims {
                            Ok(Formula::Endpoint(level, end))
                        } else {
                            Err(Failure::new(
                                Kind::IllScoped,
                                "SC.1",
                                "face variable out of scope",
                            ))
                        }
                    }
                    None => Ok(dim_eq_formula(&value, end)),
                }
            }
            Tag::FaceAnd => {
                let a = self.face_formula(node.a, env, dims, depth + 1)?;
                let b = self.face_formula(node.b, env, dims, depth + 1)?;
                Ok(Formula::And(Box::new(a), Box::new(b)))
            }
            Tag::FaceOr => {
                let a = self.face_formula(node.a, env, dims, depth + 1)?;
                let b = self.face_formula(node.b, env, dims, depth + 1)?;
                Ok(Formula::Or(Box::new(a), Box::new(b)))
            }
            Tag::FaceNot => {
                let a = self.face_formula(node.a, env, dims, depth + 1)?;
                Ok(Formula::Not(Box::new(a)))
            }
            _ => Err(Failure::new(Kind::IllTyped, "KN.3", "not a face term")),
        }
    }

    fn quote_face_closure(
        &mut self,
        levels: Levels,
        closure: &Closure,
        depth: u32,
    ) -> Result<TermId, Failure> {
        let fresh = Dim::var(levels.dim as usize);
        let face = self.eval_face_closure(closure, fresh, depth + 1)?;
        let inner = Levels::new(levels.ord, levels.dim + 1);
        self.quote_face(inner, &face, depth + 1)
    }

    /// [`Self::quote_face`] for the sibling modules that build systems.
    pub(crate) fn quote_face_public(
        &mut self,
        levels: Levels,
        face: &Face,
        depth: u32,
    ) -> Result<TermId, Failure> {
        self.quote_face(levels, face, depth)
    }

    fn quote_face(&mut self, levels: Levels, face: &Face, depth: u32) -> Result<TermId, Failure> {
        let formula = face.to_formula().ok_or_else(|| {
            Failure::new(Kind::Inconclusive, "KN.3", "order face cannot be quoted")
        })?;
        self.quote_formula(levels, &formula, depth + 1)
    }

    fn quote_formula(
        &mut self,
        levels: Levels,
        formula: &Formula,
        depth: u32,
    ) -> Result<TermId, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match formula {
            Formula::Top => Ok(self.arena.face_top()),
            Formula::Bottom => Ok(self.arena.face_bot()),
            Formula::Endpoint(level, end) => {
                let level = u32::try_from(*level)
                    .map_err(|_| internal("IN.3: dimension level overflow"))?;
                let index = levels
                    .dim
                    .checked_sub(1 + level)
                    .ok_or_else(|| internal("IN.4: dimension level out of range"))?;
                Ok(self.arena.face_eq(index, u32::from(*end)))
            }
            Formula::And(a, b) => {
                let a = self.quote_formula(levels, a, depth + 1)?;
                let b = self.quote_formula(levels, b, depth + 1)?;
                Ok(self.arena.face_and(a, b))
            }
            Formula::Or(a, b) => {
                let a = self.quote_formula(levels, a, depth + 1)?;
                let b = self.quote_formula(levels, b, depth + 1)?;
                Ok(self.arena.face_or(a, b))
            }
            Formula::Not(a) => {
                let a = self.quote_formula(levels, a, depth + 1)?;
                Ok(self.arena.face_not(a))
            }
            Formula::Le(..) => Err(Failure::new(
                Kind::Inconclusive,
                "KN.3",
                "order atom cannot be quoted as a cube face",
            )),
        }
    }

    pub(crate) fn quote_dim(
        &mut self,
        levels: Levels,
        dim: &Dim,
        depth: u32,
    ) -> Result<TermId, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        if dim.is_zero() {
            return Ok(self.arena.d0());
        }
        if dim.is_one() {
            return Ok(self.arena.d1());
        }
        let mut disjunction: Option<TermId> = None;
        for clause in dim.literal_clauses() {
            let mut conjunction: Option<TermId> = None;
            for (variable, positive) in clause {
                let variable = u32::try_from(variable)
                    .map_err(|_| internal("IN.3: dimension variable overflow"))?;
                let index = levels
                    .dim
                    .checked_sub(1 + variable)
                    .ok_or_else(|| internal("IN.4: dimension level out of range"))?;
                let mut atom = self.arena.dvar(index);
                if !positive {
                    atom = self.arena.dnot(atom);
                }
                conjunction = Some(match conjunction {
                    None => atom,
                    Some(previous) => self.arena.dand(previous, atom),
                });
            }
            let clause = match conjunction {
                Some(term) => term,
                None => self.arena.d1(),
            };
            disjunction = Some(match disjunction {
                None => clause,
                Some(previous) => self.arena.dor(previous, clause),
            });
        }
        Ok(disjunction.unwrap_or_else(|| self.arena.d0()))
    }
}

/// The face formula `dim = end` for a canonical dimension term.
fn dim_eq_formula(dim: &Dim, end: bool) -> Formula {
    let clauses = dim.literal_clauses();
    let mut outer: Option<Formula> = None;
    for clause in clauses {
        let mut inner: Option<Formula> = None;
        for (variable, positive) in clause {
            let literal_end = if positive { end } else { !end };
            let atom = Formula::Endpoint(variable, literal_end);
            inner = Some(match inner {
                None => atom,
                Some(previous) => {
                    if end {
                        Formula::And(Box::new(previous), Box::new(atom))
                    } else {
                        Formula::Or(Box::new(previous), Box::new(atom))
                    }
                }
            });
        }
        let clause = inner.unwrap_or(if end { Formula::Top } else { Formula::Bottom });
        outer = Some(match outer {
            None => clause,
            Some(previous) => {
                if end {
                    Formula::Or(Box::new(previous), Box::new(clause))
                } else {
                    Formula::And(Box::new(previous), Box::new(clause))
                }
            }
        });
    }
    outer.unwrap_or(if end { Formula::Bottom } else { Formula::Top })
}

pub(crate) fn count_ord(env: &Env) -> u32 {
    let mut cursor = env;
    let mut count = 0;
    while let Some(node) = cursor {
        if matches!(node.head, EnvEntry::Ordinary(_)) {
            count += 1;
        }
        cursor = &node.tail;
    }
    count
}

/// An upper bound on the dimension levels reachable from an environment.
///
/// The entry count is not enough: a closure may capture a dimension value
/// whose level came from a larger context, so take the larger of the two
/// (CV.14).
pub(crate) fn dim_bound(env: &Env) -> u32 {
    let mut cursor = env;
    let mut count = 0u32;
    let mut highest = 0u32;
    while let Some(node) = cursor {
        if let EnvEntry::Dimension(dim) = &node.head {
            count += 1;
            highest = highest.max(dim.level_bound() as u32);
        }
        cursor = &node.tail;
    }
    count.max(highest)
}

pub(crate) fn count_dim(env: &Env) -> u32 {
    let mut cursor = env;
    let mut count = 0;
    while let Some(node) = cursor {
        if matches!(node.head, EnvEntry::Dimension(_)) {
            count += 1;
        }
        cursor = &node.tail;
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::Limits;

    fn two() -> Rc<Val> {
        Rc::new(Val::Suc(Rc::new(Val::Suc(Rc::new(Val::Zero)))))
    }

    #[test]
    fn a_shared_subvalue_is_restricted_once() {
        // KN.10: both components are one value; so are their restrictions.
        let mut arena = Arena::new();
        let mut budget = Budget::new(&Limits::default());
        let mut ev = Evaluator::new(&mut arena, &[], &mut budget);
        let shared = two();
        let pair = Rc::new(Val::Pair(shared.clone(), shared));
        let restricted = ev.restrict(&pair, 0, false, 0).unwrap();
        let Val::Pair(first, second) = &*restricted else {
            panic!("a pair restricts to a pair");
        };
        assert!(Rc::ptr_eq(first, second));
        let again = ev.restrict(&pair, 0, false, 0).unwrap();
        assert!(Rc::ptr_eq(&restricted, &again));
        // A different target is a different restriction.
        let other = ev.restrict(&pair, 0, true, 0).unwrap();
        assert!(!Rc::ptr_eq(&restricted, &other));
    }

    #[test]
    fn the_evaluation_memos_stay_within_their_capacity() {
        // RS.8: past the capacity a memo is emptied, and results are unchanged.
        let mut arena = Arena::new();
        let mut budget = Budget::new(&Limits::default());
        let mut ev = Evaluator::new(&mut arena, &[], &mut budget);
        let mut terms = Vec::new();
        for _ in 0..MEMO_CAPACITY + 8 {
            let value = two();
            ev.restrict(&value, 0, false, 0).unwrap();
            terms.push(ev.quote(Levels::new(0, 0), &value, 0).unwrap());
        }
        assert!(ev.restricted.len() <= MEMO_CAPACITY);
        assert!(ev.quoted.len() <= MEMO_CAPACITY);
        assert!(terms.windows(2).all(|pair| pair[0] == pair[1]));
    }

    #[test]
    fn constants_bypass_the_read_back_memo_and_keys_hash_apart() {
        // RS.8: constants are read back directly, with the same result.
        use std::hash::BuildHasher;
        let mut arena = Arena::new();
        let mut budget = Budget::new(&Limits::default());
        let mut ev = Evaluator::new(&mut arena, &[], &mut budget);
        let top = Levels::new(0, 0);
        let t = ev.quote(top, &Rc::new(Val::True), 0).unwrap();
        let n = ev.quote(top, &Rc::new(Val::Nat), 0).unwrap();
        assert_eq!(ev.quoted.len(), 0);
        assert_eq!((t, n), (ev.arena.true_(), ev.arena.nat()));
        let state = std::hash::BuildHasherDefault::<MemoHasher>::default();
        let mut seen = std::collections::HashSet::new();
        for address in (0..4096usize).map(|k| k * 16) {
            for ord in 0..8u32 {
                for dim in 0..4u32 {
                    assert!(seen.insert(state.hash_one((address, ord, dim))));
                }
            }
        }
    }
}
