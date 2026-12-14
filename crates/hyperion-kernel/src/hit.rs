//! Higher inductive types, after Coquand, Huber and Mörtberg, "On Higher
//! Inductive Types in Cubical Type Theory" (LICS 2018, §3).
//!
//! A HIT `H(z : P)` is declared by constructors
//! `c : (x : A(z)) [r⃗] H(z) [∂r⃗ ↦ e(z, x, r⃗)]`: point constructors have no
//! dimensions, path and square constructors carry the full boundary of their
//! cube. The schema (HIT.1–HIT.3) is CHM's, made precise the way their paper
//! asks for: `H` occurs only as an argument type `H(z)` or as a path between
//! two earlier such arguments (strict positivity), and a boundary is built
//! from recursive arguments, their path applications and earlier
//! constructors, which keeps transport well founded.
//!
//! Composition is split into transport and homogeneous composition (CHM §3.2).
//! The homogeneous composition constructor is the kernel's stuck `comp` value
//! in a constant HIT family, so restriction, read-back and conversion are the
//! existing ones. Transport is the primitive `htrans` (`trans^i A ψ a`): in a
//! HIT family it computes by cases on the constructor (CHM §3.4, including
//! the `hcomp` correction of path constructors), elsewhere it is the
//! composition `comp^i A [ψ ↦ a] a`. A family whose parameters do not move
//! transports by the identity, as in CHM for the spheres and the torus.
//!
//! Terms are assembled in environments built for the purpose; the argument
//! types and boundaries of a declaration are stored as closed λ-terms, so they
//! can be applied in any context without index arithmetic.

use std::rc::Rc;

use crate::arena::{Arena, Node, Tag, TermId, internal};
use crate::check::{Checker, Ctx, Regime};
use crate::core::{Failure, Kind, check_depth};
use crate::face::{Dim, Solver};
use crate::value::{
    Closure, Env, EnvEntry, Evaluator, Head, Levels, Spine, Val, WallVal, count_dim, count_ord,
    dim_bound, env_cons_dim, env_cons_ord, neutral_typed,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ArgKind {
    /// An argument whose type does not mention the HIT.
    Plain,
    /// An argument of type `H(z)`.
    Rec,
    /// A path between two earlier recursive arguments.
    RecPath(usize, usize),
}

#[derive(Clone)]
pub(crate) struct Arg {
    /// `λ z x<j. A_j`, closed.
    pub(crate) wrapper: TermId,
    pub(crate) kind: ArgKind,
}

#[derive(Clone)]
pub(crate) struct CtorSpec {
    pub(crate) args: Vec<Arg>,
    pub(crate) dims: usize,
    /// Boundary walls: a face over the constructor's dimensions and the closed
    /// `λ z x. ⟨r⃗⟩ e`.
    pub(crate) walls: Vec<(TermId, TermId)>,
}

#[derive(Clone)]
pub(crate) struct HitSpec {
    pub(crate) decl: u32,
    pub(crate) params: usize,
    /// `Π z : P. U ℓ`.
    pub(crate) ty: Rc<Val>,
    pub(crate) ctors: Vec<CtorSpec>,
}

fn fail(rule: &'static str, message: &'static str) -> Failure {
    Failure::new(Kind::IllTyped, rule, message)
}

/// The specification of a HIT, from the library or the declaration in progress.
pub(crate) fn spec(ev: &Evaluator, decl: u32) -> Result<Rc<HitSpec>, Failure> {
    if let Some(global) = ev.globals.get(decl as usize) {
        return global
            .hit
            .clone()
            .ok_or_else(|| fail("HIT.1", "not a higher inductive type"));
    }
    match &ev.pending {
        Some(pending) if pending.decl == decl => Ok(pending.clone()),
        _ => Err(Failure::new(
            Kind::IllScoped,
            "SC.2",
            "global is forward-referenced",
        )),
    }
}

/// Whether `decl` is the HIT whose declaration is being checked.
pub(crate) fn is_pending(ev: &Evaluator, decl: u32) -> bool {
    ev.globals.len() <= decl as usize && ev.pending.as_ref().is_some_and(|p| p.decl == decl)
}

/// The type former of a HIT, before any parameter.
pub(crate) fn former(decl: u32) -> Rc<Val> {
    Rc::new(Val::Hit {
        decl,
        params: Vec::new(),
    })
}

pub(crate) fn apply_former(
    ev: &mut Evaluator,
    decl: u32,
    params: &[Rc<Val>],
    argument: Rc<Val>,
) -> Result<Rc<Val>, Failure> {
    if params.len() >= spec(ev, decl)?.params {
        return Err(fail("TY.6", "application of a non-function"));
    }
    let mut params = params.to_vec();
    params.push(argument);
    Ok(Rc::new(Val::Hit { decl, params }))
}

impl Arena {
    pub(crate) fn con(&mut self, decl: u32, ctor: u32, terms: TermId, dims: TermId) -> TermId {
        self.intern(Node::new(Tag::Con, decl, ctor, terms, dims))
    }

    pub(crate) fn hit_elim(&mut self, motive: TermId, cases: TermId, scrutinee: TermId) -> TermId {
        self.intern(Node::new(Tag::HitElim, motive, cases, scrutinee, 0))
    }

    pub(crate) fn htrans(&mut self, family: TermId, face: TermId, base: TermId) -> TermId {
        self.intern(Node::new(Tag::HTrans, family, face, base, 0))
    }

    fn hparam(&mut self, family: TermId, dim: TermId, index: u32) -> TermId {
        self.intern(Node::new(Tag::HParam, family, dim, index, 0))
    }

    fn term_list(&mut self, items: &[TermId]) -> TermId {
        let mut list = self.terms_nil();
        for item in items.iter().rev() {
            list = self.terms_cons(*item, list);
        }
        list
    }

    fn dim_list(&mut self, items: &[TermId]) -> TermId {
        let mut list = self.dims_nil();
        for item in items.iter().rev() {
            list = self.dims_cons(*item, list);
        }
        list
    }

    /// Rebuild a HIT node with every child mapped; the callback receives the
    /// number of ordinary binders the slot adds (the motive binds one).
    pub(crate) fn map_hit(
        &mut self,
        node: Node,
        mut f: impl FnMut(&mut Arena, TermId, u32) -> Result<TermId, Failure>,
    ) -> Result<TermId, Failure> {
        if matches!(node.tag, Tag::Data | Tag::Ctor) {
            return Err(fail("HIT.0", "a declaration body inside a term"));
        }
        let mut fields = [node.a, node.b, node.c, node.d];
        for (slot, field) in fields.iter_mut().enumerate().take(node.tag.arity()) {
            if node.tag.is_child(slot) {
                let binds = u32::from(node.tag == Tag::HitElim && slot == 0);
                *field = f(self, *field, binds)?;
            }
        }
        Ok(self.intern(Node::new(
            node.tag, fields[0], fields[1], fields[2], fields[3],
        )))
    }
}

/// The items of a term, dimension or wall list.
fn items(arena: &Arena, mut list: TermId) -> Result<Vec<TermId>, Failure> {
    let mut out = Vec::new();
    loop {
        let node = arena.node(list);
        match node.tag {
            Tag::TermsNil | Tag::DimsNil => return Ok(out),
            Tag::TermsCons | Tag::DimsCons => {
                out.push(node.a);
                list = node.b;
            }
            _ => return Err(fail("KN.2", "malformed list")),
        }
    }
}

fn wall_items(arena: &Arena, mut list: TermId) -> Result<Vec<(TermId, TermId)>, Failure> {
    let mut out = Vec::new();
    loop {
        let node = arena.node(list);
        match node.tag {
            Tag::WallsEmpty => return Ok(out),
            Tag::Wall => {
                out.push((node.a, node.b));
                list = node.c;
            }
            _ => return Err(fail("KN.2", "malformed wall list")),
        }
    }
}

/// Apply a closed wrapper to ordinary arguments, then to dimensions.
fn apply_wrapper(
    ev: &mut Evaluator,
    wrapper: TermId,
    ords: &[Rc<Val>],
    dims: &[Dim],
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let mut value = ev.eval(wrapper, &None, depth + 1)?;
    for arg in ords {
        value = ev.apply(&value, arg.clone(), depth + 1)?;
    }
    for dim in dims {
        value = ev.apply_dim(&value, dim.clone(), depth + 1)?;
    }
    Ok(value)
}

/// A constructor value: on a boundary face it is the boundary (HIT.2).
pub(crate) fn make_con(
    ev: &mut Evaluator,
    decl: u32,
    ctor: u32,
    terms: Vec<Rc<Val>>,
    dims: Vec<Dim>,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let spec = spec(ev, decl)?;
    let c = spec
        .ctors
        .get(ctor as usize)
        .ok_or_else(|| fail("HIT.2", "no such constructor"))?;
    let mut env = None;
    for dim in &dims {
        env = env_cons_dim(dim.clone(), &env);
    }
    for &(face, wrapper) in &c.walls {
        if ev.eval_face_env(face, &env, depth + 1)?.is_top() {
            return apply_wrapper(ev, wrapper, &terms, &dims, depth + 1);
        }
    }
    Ok(Rc::new(Val::Con {
        decl,
        ctor,
        terms,
        dims,
    }))
}

pub(crate) fn eval(
    ev: &mut Evaluator,
    node: Node,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    match node.tag {
        Tag::Con => {
            let mut terms = Vec::new();
            for term in items(ev.arena, node.c)? {
                terms.push(ev.eval(term, env, depth + 1)?);
            }
            let mut dims = Vec::new();
            for dim in items(ev.arena, node.d)? {
                dims.push(ev.eval_dim(dim, env, depth + 1)?);
            }
            make_con(ev, node.a, node.b, terms, dims, depth + 1)
        }
        Tag::HitElim => {
            let scrutinee = ev.eval(node.c, env, depth + 1)?;
            let motive = Closure {
                env: env.clone(),
                body: node.a,
            };
            let cases = Closure {
                env: env.clone(),
                body: node.b,
            };
            elim(ev, &motive, &cases, scrutinee, depth + 1)
        }
        Tag::HTrans => {
            let base = ev.eval(node.c, env, depth + 1)?;
            trans(ev, node.a, node.b, base, env, depth + 1)
        }
        Tag::HParam => {
            let dim = ev.eval_dim(node.b, env, depth + 1)?;
            let family = ev.eval(node.a, &env_cons_dim(dim, env), depth + 1)?;
            match &*family {
                Val::Hit { params, .. } => params
                    .get(node.c as usize)
                    .cloned()
                    .ok_or_else(|| internal("HIT: parameter out of range")),
                _ => Err(internal("HIT: parameter of a non-HIT family")),
            }
        }
        _ => Err(fail("HIT.0", "a declaration body inside a term")),
    }
}

pub(crate) fn restrict(
    ev: &mut Evaluator,
    value: &Rc<Val>,
    level: usize,
    target: &Dim,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let restrict_all = |ev: &mut Evaluator, values: &[Rc<Val>]| -> Result<Vec<Rc<Val>>, Failure> {
        values
            .iter()
            .map(|v| ev.restrict_dim(v, level, target, depth + 1))
            .collect()
    };
    match &**value {
        Val::Hit { decl, params } => Ok(Rc::new(Val::Hit {
            decl: *decl,
            params: restrict_all(ev, params)?,
        })),
        Val::Con {
            decl,
            ctor,
            terms,
            dims,
        } => {
            let terms = restrict_all(ev, terms)?;
            let dims = dims.iter().map(|d| d.substitute(level, target)).collect();
            make_con(ev, *decl, *ctor, terms, dims, depth + 1)
        }
        Val::HTrans { family, face, base } => {
            let env = ev.restrict_env(&family.env, level, target, depth + 1)?;
            let base = ev.restrict_dim(base, level, target, depth + 1)?;
            trans(ev, family.body, face.body, base, &env, depth + 1)
        }
        Val::HElim {
            motive,
            cases,
            scrutinee,
        } => {
            let env = ev.restrict_env(&motive.env, level, target, depth + 1)?;
            let scrutinee = ev.restrict_dim(scrutinee, level, target, depth + 1)?;
            let motive = Closure {
                env: env.clone(),
                body: motive.body,
            };
            let cases = Closure {
                env,
                body: cases.body,
            };
            elim(ev, &motive, &cases, scrutinee, depth + 1)
        }
        _ => Ok(value.clone()),
    }
}

pub(crate) fn quote(
    ev: &mut Evaluator,
    levels: Levels,
    value: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    check_depth(depth)?;
    match &**value {
        Val::Hit { decl, params } => {
            let mut term = ev.arena.global(*decl);
            for param in params {
                let param = ev.quote(levels, param, depth + 1)?;
                term = ev.arena.app(term, param);
            }
            Ok(term)
        }
        Val::Con {
            decl,
            ctor,
            terms,
            dims,
        } => {
            let mut quoted = Vec::with_capacity(terms.len());
            for term in terms {
                quoted.push(ev.quote(levels, term, depth + 1)?);
            }
            let mut dim_terms = Vec::with_capacity(dims.len());
            for dim in dims {
                dim_terms.push(ev.quote_dim(levels, dim, depth + 1)?);
            }
            let terms = ev.arena.term_list(&quoted);
            let dims = ev.arena.dim_list(&dim_terms);
            Ok(ev.arena.con(*decl, *ctor, terms, dims))
        }
        Val::HTrans { family, face, base } => {
            let family = ev.quote_closure_dim(levels, family, depth + 1)?;
            let face = ev.eval_face_env(face.body, &face.env, depth + 1)?;
            let face = ev.quote_face_public(levels, &face, depth + 1)?;
            let base = ev.quote(levels, base, depth + 1)?;
            Ok(ev.arena.htrans(family, face, base))
        }
        Val::HElim {
            motive,
            cases,
            scrutinee,
        } => {
            let motive = ev.quote_closure(levels, motive, depth + 1)?;
            let mut quoted = Vec::new();
            for case in items(ev.arena, cases.body)? {
                let value = ev.eval(case, &cases.env, depth + 1)?;
                quoted.push(ev.quote(levels, &value, depth + 1)?);
            }
            let cases = ev.arena.term_list(&quoted);
            let scrutinee = ev.quote(levels, scrutinee, depth + 1)?;
            Ok(ev.arena.hit_elim(motive, cases, scrutinee))
        }
        _ => Err(internal("HIT: read-back of a non-HIT value")),
    }
}

/// Replay the entries of `top` above `bottom`. Terms of `top` keep their
/// indices; terms of `bottom` move up by the counts of `top`.
fn stack(top: &Env, bottom: &Env) -> Env {
    let mut entries = Vec::new();
    let mut cursor = top;
    while let Some(node) = cursor {
        entries.push(&node.head);
        cursor = &node.tail;
    }
    let mut env = bottom.clone();
    for entry in entries.into_iter().rev() {
        env = match entry {
            EnvEntry::Ordinary(value) => env_cons_ord(value.clone(), &env),
            EnvEntry::Dimension(dim) => env_cons_dim(dim.clone(), &env),
        };
    }
    env
}

/// Whether a stuck composition is the formal `hcomp` of a HIT: its family is
/// a HIT whose parameters do not depend on the composition dimension.
fn is_formal(ev: &mut Evaluator, family: &Closure, depth: u32) -> Result<bool, Failure> {
    let fresh = Dim::var(dim_bound(&family.env) as usize);
    let value = ev.eval_closure_dim(family, fresh, depth + 1)?;
    Ok(matches!(&*value, Val::Hit { .. }) && !ev.mentions_dim(family.body, 0, 0, depth + 1)?)
}

/// Shift a term by `ords` ordinary and `dims` dimension levels; `cut` is the
/// number of ordinary binders the term sits under, `dim_cut` the dimension
/// binders.
fn lift(
    arena: &mut Arena,
    term: TermId,
    cut: u32,
    ords: u32,
    dim_cut: u32,
    dims: u32,
) -> Result<TermId, Failure> {
    let term = arena.shift(term, cut, ords, 0)?;
    arena.shift_dim(term, dim_cut, dims, 0)
}

// ---------------------------------------------------------------------------
// Elimination (HIT.5)
// ---------------------------------------------------------------------------

pub(crate) fn elim(
    ev: &mut Evaluator,
    motive: &Closure,
    cases: &Closure,
    scrutinee: Rc<Val>,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    match &*scrutinee {
        Val::Con {
            decl,
            ctor,
            terms,
            dims,
        } => elim_con(ev, motive, cases, *decl, *ctor, terms, dims, depth + 1),
        Val::Comp {
            family,
            base,
            walls,
        } if is_formal(ev, family, depth + 1)? => {
            elim_hcomp(ev, motive, cases, family, base, walls, depth + 1)
        }
        Val::FSplit { face, left, right } => {
            let (face, left, right) = (face.clone(), left.clone(), right.clone());
            crate::fsplit::map_branches(ev, &face, &left, &right, depth + 1, |ev, side| {
                elim(ev, motive, cases, side.clone(), depth + 1)
            })
        }
        _ => Ok(Rc::new(Val::HElim {
            motive: motive.clone(),
            cases: cases.clone(),
            scrutinee,
        })),
    }
}

/// `f (c a⃗ r⃗) = case_c a⃗ (f a_rec)… r⃗`.
#[allow(clippy::too_many_arguments)]
fn elim_con(
    ev: &mut Evaluator,
    motive: &Closure,
    cases: &Closure,
    decl: u32,
    ctor: u32,
    terms: &[Rc<Val>],
    dims: &[Dim],
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let spec = spec(ev, decl)?;
    let c = &spec.ctors[ctor as usize];
    let args = &terms[spec.params..];
    let (n, d) = (args.len() as u32, dims.len() as u32);
    let mut env = motive.env.clone();
    for arg in args {
        env = env_cons_ord(arg.clone(), &env);
    }
    for dim in dims {
        env = env_cons_dim(dim.clone(), &env);
    }
    let arena = &mut *ev.arena;
    let case = *items(arena, cases.body)?
        .get(ctor as usize)
        .ok_or_else(|| fail("HIT.5", "a case is missing"))?;
    let mut term = lift(arena, case, 0, n, 0, d)?;
    let motive_t = lift(arena, motive.body, 1, n, 0, d)?;
    let cases_t = lift(arena, cases.body, 0, n, 0, d)?;
    for l in 0..n {
        let var = arena.var(n - 1 - l);
        term = arena.app(term, var);
    }
    for (l, arg) in c.args.iter().enumerate() {
        let var = arena.var(n - 1 - l as u32);
        let ih = match arg.kind {
            ArgKind::Plain => continue,
            ArgKind::Rec => arena.hit_elim(motive_t, cases_t, var),
            ArgKind::RecPath(..) => {
                let motive_i = arena.shift_dim(motive_t, 0, 1, 0)?;
                let cases_i = arena.shift_dim(cases_t, 0, 1, 0)?;
                let i = arena.dvar(0);
                let at = arena.path_app(var, i);
                let body = arena.hit_elim(motive_i, cases_i, at);
                arena.path_lam(body)
            }
        };
        term = arena.app(term, ih);
    }
    for k in 0..d {
        let dim = arena.dvar(d - 1 - k);
        term = arena.path_app(term, dim);
    }
    ev.eval(term, &env, depth + 1)
}

/// `f (hcomp^i [φ ↦ u] u0) = comp^i M(v i) [φ ↦ f (u i)] (f u0)` with
/// `v = hfill^i [φ ↦ u] u0` (CHM §3.3.1).
#[allow(clippy::too_many_arguments)]
fn elim_hcomp(
    ev: &mut Evaluator,
    motive: &Closure,
    cases: &Closure,
    family: &Closure,
    base: &Rc<Val>,
    walls: &[WallVal],
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let inner = &family.env;
    let (wo, wd) = (count_ord(inner), count_dim(inner));
    let env = env_cons_ord(base.clone(), &stack(inner, &motive.env));
    let arena = &mut *ev.arena;
    let family_t = arena.shift(family.body, 0, 1, 0)?;
    let mut parts = Vec::with_capacity(walls.len());
    let mut system = arena.walls_empty();
    for wall in walls.iter().rev() {
        let face = arena.shift(wall.face.body, 0, 1, 0)?;
        let term = arena.shift(wall.term.body, 0, 1, 0)?;
        parts.push((face, term));
        system = arena.wall(face, term, system);
    }
    let base_t = arena.var(0);
    let fill = crate::kan::fill_term(arena, family_t, base_t, system)?;
    let motive_t = lift(arena, motive.body, 1, wo + 1, 0, wd)?;
    let cases_t = lift(arena, cases.body, 0, wo + 1, 0, wd)?;
    let motive_i = arena.shift_dim(motive_t, 0, 1, 0)?;
    let cases_i = arena.shift_dim(cases_t, 0, 1, 0)?;
    let line = arena.instantiate_top(motive_i, fill, 0)?;
    let start = arena.hit_elim(motive_t, cases_t, base_t);
    let mut out = arena.walls_empty();
    for &(face, term) in &parts {
        let eliminated = arena.hit_elim(motive_i, cases_i, term);
        out = arena.wall(face, eliminated, out);
    }
    let term = arena.comp(line, start, out);
    ev.eval(term, &env, depth + 1)
}

// ---------------------------------------------------------------------------
// Transport and composition (HIT.4)
// ---------------------------------------------------------------------------

/// A HIT family `λi. H(u(i))` written in some context: `family` is under its
/// own dimension binder.
struct Line {
    decl: u32,
    params: u32,
    family: TermId,
}

impl Line {
    /// The parameters `u(t)`, where `extra` dimension binders separate the
    /// family's context from `t`'s.
    fn params_at(&self, arena: &mut Arena, extra: u32, t: TermId) -> Result<Vec<TermId>, Failure> {
        let family = arena.shift_dim(self.family, 1, extra, 0)?;
        Ok((0..self.params)
            .map(|k| arena.hparam(family, t, k))
            .collect())
    }

    /// `H(u(t))`.
    fn hit_at(&self, arena: &mut Arena, extra: u32, t: TermId) -> Result<TermId, Failure> {
        let mut term = arena.global(self.decl);
        for param in self.params_at(arena, extra, t)? {
            term = arena.app(term, param);
        }
        Ok(term)
    }
}

/// `trans^i A ψ a`, the family and face written in `env`.
pub(crate) fn trans(
    ev: &mut Evaluator,
    family: TermId,
    face: TermId,
    base: Rc<Val>,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    if ev.eval_face_env(face, env, depth + 1)?.is_top() {
        return Ok(base);
    }
    let fresh = Dim::var(dim_bound(env) as usize);
    let at = ev.eval(family, &env_cons_dim(fresh, env), depth + 1)?;
    let Val::Hit { decl, .. } = &*at else {
        return ctrans(ev, family, face, base, env, depth + 1);
    };
    let decl = *decl;
    if !ev.mentions_dim(family, 0, 0, depth + 1)? {
        return Ok(base);
    }
    match &*base {
        Val::Con {
            ctor, terms, dims, ..
        } => trans_con(ev, decl, family, face, *ctor, terms, dims, env, depth + 1),
        Val::Comp {
            family: inner,
            base: start,
            walls,
        } if is_formal(ev, inner, depth + 1)? => {
            trans_hcomp(ev, decl, family, face, inner, start, walls, env, depth + 1)
        }
        Val::FSplit {
            face: split,
            left,
            right,
        } => {
            let (split, left, right) = (split.clone(), left.clone(), right.clone());
            crate::fsplit::map_branches(ev, &split, &left, &right, depth + 1, |ev, side| {
                trans(ev, family, face, side.clone(), env, depth + 1)
            })
        }
        _ => Ok(Rc::new(Val::HTrans {
            family: Closure {
                env: env.clone(),
                body: family,
            },
            face: Closure {
                env: env.clone(),
                body: face,
            },
            base,
        })),
    }
}

/// Transport in a type with its own composition: `comp^i A [ψ ↦ a] a`.
fn ctrans(
    ev: &mut Evaluator,
    family: TermId,
    face: TermId,
    base: Rc<Val>,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let env = env_cons_ord(base, env);
    let arena = &mut *ev.arena;
    let family = arena.shift(family, 0, 1, 0)?;
    let face = lift(arena, face, 0, 1, 0, 1)?;
    let base = arena.var(0);
    let empty = arena.walls_empty();
    let walls = arena.wall(face, base, empty);
    let term = arena.comp(family, base, walls);
    ev.eval(term, &env, depth + 1)
}

/// CHM §3.4: transport the arguments along the telescope, then correct the
/// boundary of a higher constructor with an `hcomp`.
#[allow(clippy::too_many_arguments)]
fn trans_con(
    ev: &mut Evaluator,
    decl: u32,
    family: TermId,
    face: TermId,
    ctor: u32,
    terms: &[Rc<Val>],
    dims: &[Dim],
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let spec = spec(ev, decl)?;
    let c = spec.ctors[ctor as usize].clone();
    let m = spec.params;
    let args = &terms[m..];
    let (n, d) = (args.len() as u32, dims.len() as u32);
    // The context C: `env`, the arguments, the constructor itself, its dims.
    let mut cenv = env.clone();
    for arg in args {
        cenv = env_cons_ord(arg.clone(), &cenv);
    }
    let original = Rc::new(Val::Con {
        decl,
        ctor,
        terms: terms.to_vec(),
        dims: dims.to_vec(),
    });
    cenv = env_cons_ord(original, &cenv);
    for dim in dims {
        cenv = env_cons_dim(dim.clone(), &cenv);
    }
    let arena = &mut *ev.arena;
    let line = Line {
        decl,
        params: m as u32,
        family: lift(arena, family, 0, n + 1, 1, d)?,
    };
    let psi = lift(arena, face, 0, n + 1, 0, d)?;
    let psi_i = arena.shift_dim(psi, 0, 1, 0)?;
    // ṽ(i) = transFill^i of the telescope, in C, i.
    let mut fill: Vec<TermId> = Vec::with_capacity(c.args.len());
    let mut moved: Vec<TermId> = Vec::with_capacity(c.args.len());
    for (l, arg) in c.args.iter().enumerate() {
        let var = arena.var(n - l as u32);
        // The family of the fill, under its binder j in C, i: A(u(i ∧ j), ṽ(i ∧ j)).
        let (i, j) = (arena.dvar(1), arena.dvar(0));
        let meet = arena.dand(i, j);
        let mut fam = arg.wrapper;
        for param in line.params_at(arena, 2, meet)? {
            fam = arena.app(fam, param);
        }
        for &previous in &fill {
            let lifted = arena.shift_dim(previous, 0, 1, 0)?;
            let (i, j) = (arena.dvar(1), arena.dvar(0));
            let meet = arena.dand(i, j);
            let at = arena.subst_dim(lifted, 1, meet, 0)?;
            fam = arena.app(fam, at);
        }
        let start = arena.face_eq(0, 0);
        let fill_face = arena.face_or(psi_i, start);
        // The transported argument, the (i = 1) face of the fill, in C.
        let mut target = arg.wrapper;
        let j = arena.dvar(0);
        for param in line.params_at(arena, 1, j)? {
            target = arena.app(target, param);
        }
        for &previous in &fill {
            target = arena.app(target, previous);
        }
        fill.push(arena.htrans(fam, fill_face, var));
        moved.push(arena.htrans(target, psi, var));
    }
    let one = arena.d1();
    let mut list = line.params_at(arena, 0, one)?;
    list.extend(&moved);
    let terms_t = arena.term_list(&list);
    let dim_terms: Vec<TermId> = (0..d).map(|k| arena.dvar(d - 1 - k)).collect();
    let dims_t = arena.dim_list(&dim_terms);
    let candidate = arena.con(decl, ctor, terms_t, dims_t);
    let term = if c.dims == 0 {
        candidate
    } else {
        // hcomp^i H(u(1)) [∂r⃗ ↦ α(1 - i), ψ ↦ c a⃗ r⃗] candidate, where
        // α(i) = trans^j H(u(i ∨ j)) (ψ ∨ i = 1) e(u(i), ṽ(i), r⃗).
        let original = arena.var(0);
        let empty = arena.walls_empty();
        let mut walls = arena.wall(psi_i, original, empty);
        for &(boundary_face, wrapper) in c.walls.iter().rev() {
            let i = arena.dvar(0);
            let mut side = wrapper;
            for param in line.params_at(arena, 1, i)? {
                side = arena.app(side, param);
            }
            for &value in &fill {
                side = arena.app(side, value);
            }
            for k in 0..d {
                let dim = arena.dvar(d - k);
                side = arena.path_app(side, dim);
            }
            let (i, j) = (arena.dvar(1), arena.dvar(0));
            let join = arena.dor(i, j);
            let target = line.hit_at(arena, 2, join)?;
            let end = arena.face_eq(0, 1);
            let squeeze_face = arena.face_or(psi_i, end);
            let alpha = arena.htrans(target, squeeze_face, side);
            let i = arena.dvar(0);
            let reversed_dim = arena.dnot(i);
            let reversed = arena.subst_dim(alpha, 0, reversed_dim, 0)?;
            let wall_face = arena.shift_dim(boundary_face, 0, 1, 0)?;
            walls = arena.wall(wall_face, reversed, walls);
        }
        let one = arena.d1();
        let target = line.hit_at(arena, 1, one)?;
        arena.comp(target, candidate, walls)
    };
    ev.eval(term, &cenv, depth + 1)
}

/// `trans (hcomp^j [φ ↦ u] u0) = hcomp^j [φ ↦ trans (u j)] (trans u0)`.
#[allow(clippy::too_many_arguments)]
fn trans_hcomp(
    ev: &mut Evaluator,
    decl: u32,
    family: TermId,
    face: TermId,
    inner: &Closure,
    start: &Rc<Val>,
    walls: &[WallVal],
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let params = spec(ev, decl)?.params as u32;
    let (eo, ed) = (count_ord(env), count_dim(env));
    let nenv = env_cons_ord(start.clone(), &stack(env, &inner.env));
    let arena = &mut *ev.arena;
    let family = arena.shift(family, 0, 1, 0)?;
    let face = arena.shift(face, 0, 1, 0)?;
    let line = Line {
        decl,
        params,
        family,
    };
    let family_j = arena.shift_dim(family, 1, 1, 0)?;
    let face_j = arena.shift_dim(face, 0, 1, 0)?;
    let mut out = arena.walls_empty();
    for wall in walls.iter().rev() {
        let wall_face = lift(arena, wall.face.body, 0, eo + 1, 1, ed)?;
        let wall_term = lift(arena, wall.term.body, 0, eo + 1, 1, ed)?;
        let moved = arena.htrans(family_j, face_j, wall_term);
        out = arena.wall(wall_face, moved, out);
    }
    let base = arena.var(0);
    let moved = arena.htrans(family, face, base);
    let one = arena.d1();
    let target = line.hit_at(arena, 1, one)?;
    let term = arena.comp(target, moved, out);
    ev.eval(term, &nenv, depth + 1)
}

/// Composition in a HIT family that moves (CHM §3.2):
/// `comp^i A [φ ↦ u] u0 = hcomp^i A(1) [φ ↦ squeeze^i u] (trans^i A u0)`,
/// `squeeze^i u = trans^j A(i ∨ j) (i = 1) (u i)`.
pub(crate) fn comp(
    ev: &mut Evaluator,
    decl: u32,
    family: TermId,
    base: &Rc<Val>,
    walls: &[WallVal],
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let params = spec(ev, decl)?.params as u32;
    let nenv = env_cons_ord(base.clone(), env);
    let arena = &mut *ev.arena;
    let family = arena.shift(family, 0, 1, 0)?;
    let line = Line {
        decl,
        params,
        family,
    };
    let lifted = arena.shift_dim(family, 1, 1, 0)?;
    let (i, j) = (arena.dvar(1), arena.dvar(0));
    let join = arena.dor(i, j);
    let squeezed = arena.subst_dim(lifted, 0, join, 0)?;
    let end = arena.face_eq(0, 1);
    let mut out = arena.walls_empty();
    for wall in walls.iter().rev() {
        let face = arena.shift(wall.face.body, 0, 1, 0)?;
        let term = arena.shift(wall.term.body, 0, 1, 0)?;
        let side = arena.htrans(squeezed, end, term);
        out = arena.wall(face, side, out);
    }
    let start = arena.var(0);
    let bottom = arena.face_bot();
    let moved = arena.htrans(family, bottom, start);
    let one = arena.d1();
    let target = line.hit_at(arena, 1, one)?;
    let term = arena.comp(target, moved, out);
    ev.eval(term, &nenv, depth + 1)
}

// ---------------------------------------------------------------------------
// Declarations (HIT.1–HIT.3)
// ---------------------------------------------------------------------------

/// Whether a term mentions the HIT `decl`.
fn mentions_global(arena: &Arena, term: TermId, decl: u32) -> bool {
    let node = arena.node(term);
    if (node.tag == Tag::Global || node.tag == Tag::Con) && node.a == decl {
        return true;
    }
    let fields = [node.a, node.b, node.c, node.d];
    (0..node.tag.arity())
        .any(|slot| node.tag.is_child(slot) && mentions_global(arena, fields[slot], decl))
}

/// Whether a term is `H` applied to exactly the parameters, under `depth`
/// argument binders.
fn is_self(arena: &Arena, term: TermId, decl: u32, params: usize, depth: usize) -> bool {
    let mut args = Vec::new();
    let mut cursor = term;
    while arena.node(cursor).tag == Tag::App {
        args.push(arena.node(cursor).b);
        cursor = arena.node(cursor).a;
    }
    args.reverse();
    let head = arena.node(cursor);
    head.tag == Tag::Global
        && head.a == decl
        && args.len() == params
        && args.iter().enumerate().all(|(p, &arg)| {
            let node = arena.node(arg);
            node.tag == Tag::Var && node.a as usize == params - 1 - p + depth
        })
}

/// Strict positivity: classify an argument type (HIT.3).
fn classify(
    arena: &Arena,
    term: TermId,
    decl: u32,
    params: usize,
    args: &[Arg],
) -> Result<ArgKind, Failure> {
    let depth = args.len();
    if !mentions_global(arena, term, decl) {
        return Ok(ArgKind::Plain);
    }
    if is_self(arena, term, decl, params, depth) {
        return Ok(ArgKind::Rec);
    }
    let node = arena.node(term);
    if node.tag == Tag::PathP && is_self(arena, node.a, decl, params, depth) {
        let (x, y) = (arena.node(node.b), arena.node(node.c));
        if x.tag == Tag::Var
            && y.tag == Tag::Var
            && (x.a as usize) < depth
            && (y.a as usize) < depth
        {
            let (px, py) = (depth - 1 - x.a as usize, depth - 1 - y.a as usize);
            if args[px].kind == ArgKind::Rec && args[py].kind == ArgKind::Rec {
                return Ok(ArgKind::RecPath(px, py));
            }
        }
    }
    Err(fail(
        "HIT.3",
        "the HIT may only occur as H(params) or as a path between recursive arguments",
    ))
}

/// The boundary grammar: recursive arguments, their path applications, and
/// earlier constructors at the same parameters (HIT.2).
fn in_grammar(arena: &Arena, term: TermId, spec: &HitSpec, ctor: usize, args: &[Arg]) -> bool {
    let n = args.len();
    let kind_of = |index: u32| {
        (index as usize)
            .lt(&n)
            .then(|| args[n - 1 - index as usize].kind)
    };
    let node = arena.node(term);
    match node.tag {
        Tag::Var => kind_of(node.a) == Some(ArgKind::Rec),
        Tag::PathApp => {
            let path = arena.node(node.a);
            path.tag == Tag::Var && matches!(kind_of(path.a), Some(ArgKind::RecPath(..)))
        }
        Tag::Con if node.a == spec.decl && (node.b as usize) < ctor => {
            let Ok(terms) = items(arena, node.c) else {
                return false;
            };
            let inner = &spec.ctors[node.b as usize];
            if terms.len() != spec.params + inner.args.len() {
                return false;
            }
            let params_exact = terms[..spec.params].iter().enumerate().all(|(p, &t)| {
                let v = arena.node(t);
                v.tag == Tag::Var && v.a as usize == spec.params - 1 - p + n
            });
            params_exact
                && inner
                    .args
                    .iter()
                    .zip(&terms[spec.params..])
                    .all(|(arg, &t)| match arg.kind {
                        ArgKind::Plain => !mentions_global(arena, t, spec.decl),
                        ArgKind::Rec => in_grammar(arena, t, spec, ctor, args),
                        ArgKind::RecPath(..) => {
                            let v = arena.node(t);
                            v.tag == Tag::Var && matches!(kind_of(v.a), Some(ArgKind::RecPath(..)))
                        }
                    })
        }
        _ => false,
    }
}

/// Wrap a term in `ords` λ-binders around `dims` path abstractions.
fn wrap(arena: &mut Arena, term: TermId, ords: usize, dims: usize) -> TermId {
    let mut out = term;
    for _ in 0..dims {
        out = arena.path_lam(out);
    }
    for _ in 0..ords {
        out = arena.lam(out);
    }
    out
}

/// Check a `data` declaration; the result is its type and specification.
pub(crate) fn check_data(
    chk: &mut Checker,
    decl: u32,
    ty: TermId,
    body: TermId,
) -> Result<(Rc<Val>, Rc<HitSpec>), Failure> {
    let node = chk.ev.arena.node(body);
    let level = node.a;
    let mut ctx = Ctx::new();
    let (_, ty_value) = chk.check_type(&mut ctx, ty, 0)?;
    let mut current = ty_value.clone();
    let mut params = 0usize;
    loop {
        match &*current {
            Val::Pi(domain, codomain) => {
                let fresh = neutral_typed(ctx.ord_levels(), domain.clone());
                ctx.push_ty(domain.clone());
                current = chk.ev.eval_closure(codomain, fresh, 0)?;
                params += 1;
            }
            Val::Univ(found) if *found == level => break,
            _ => return Err(fail("HIT.1", "a HIT is declared as Π params. U level")),
        }
    }
    let mut spec = HitSpec {
        decl,
        params,
        ty: ty_value.clone(),
        ctors: Vec::new(),
    };
    chk.ev.pending = Some(Rc::new(spec.clone()));
    let outcome = check_ctors(chk, &mut ctx, &mut spec, level, node.b);
    chk.ev.pending = None;
    outcome?;
    Ok((ty_value, Rc::new(spec)))
}

fn check_ctors(
    chk: &mut Checker,
    ctx: &mut Ctx,
    spec: &mut HitSpec,
    level: u32,
    list: TermId,
) -> Result<(), Failure> {
    let ctor_ids = items(chk.ev.arena, list)?;
    for (k, &id) in ctor_ids.iter().enumerate() {
        let node = chk.ev.arena.node(id);
        if node.tag != Tag::Ctor {
            return Err(fail("HIT.1", "a constructor was expected"));
        }
        let mut args: Vec<Arg> = Vec::new();
        let arg_types = items(chk.ev.arena, node.a)?;
        for &ty in &arg_types {
            let kind = classify(chk.ev.arena, ty, spec.decl, spec.params, &args)?;
            let (found, value) = chk.check_type(ctx, ty, 0)?;
            if found > level {
                return Err(fail("HIT.3", "an argument type lives in a larger universe"));
            }
            let wrapper = wrap(chk.ev.arena, ty, spec.params + args.len(), 0);
            args.push(Arg { wrapper, kind });
            ctx.push_ty(value);
        }
        let dims = node.b as usize;
        for _ in 0..dims {
            ctx.push_dim(Regime::Cubical)?;
        }
        let walls = wall_items(chk.ev.arena, node.c)?;
        let outcome = check_boundary(chk, ctx, spec, k, &args, dims, &walls);
        for _ in 0..(dims + arg_types.len()) {
            ctx.pop();
        }
        spec.ctors.push(CtorSpec {
            args,
            dims,
            walls: outcome?,
        });
        chk.ev.pending = Some(Rc::new(spec.clone()));
    }
    Ok(())
}

/// The boundary of constructor `ctor`: exactly the cube's boundary, in the
/// grammar, well typed, and compatible where two walls meet (HIT.2).
fn check_boundary(
    chk: &mut Checker,
    ctx: &mut Ctx,
    spec: &HitSpec,
    ctor: usize,
    args: &[Arg],
    dims: usize,
    walls: &[(TermId, TermId)],
) -> Result<Vec<(TermId, TermId)>, Failure> {
    if dims == 0 {
        return if walls.is_empty() {
            Ok(Vec::new())
        } else {
            Err(fail("HIT.2", "a point constructor has no boundary"))
        };
    }
    let arena = &mut *chk.ev.arena;
    let mut boundary = arena.face_bot();
    for index in 0..dims as u32 {
        let zero = arena.face_eq(index, 0);
        let one = arena.face_eq(index, 1);
        let both = arena.face_or(zero, one);
        boundary = arena.face_or(boundary, both);
    }
    let mut union = arena.face_bot();
    for &(face, _) in walls {
        union = arena.face_or(union, face);
    }
    let boundary = chk.eval_face_in(ctx, boundary, 0)?;
    let union = chk.eval_face_in(ctx, union, 0)?;
    let mut solver = Solver::new(1_000_000);
    if !solver.implies(&boundary, &union)? || !solver.implies(&union, &boundary)? {
        return Err(fail(
            "HIT.2",
            "the boundary must be exactly the boundary of the cube",
        ));
    }
    // H(z) at the parameters in scope.
    let levels = ctx.levels();
    let env = ctx.env();
    let mut params = Vec::with_capacity(spec.params);
    for p in 0..spec.params as u32 {
        let var = chk.ev.arena.var(levels.ord - 1 - p);
        params.push(chk.ev.eval(var, &env, 0)?);
    }
    let self_ty = Rc::new(Val::Hit {
        decl: spec.decl,
        params,
    });
    let mut values = Vec::with_capacity(walls.len());
    for &(face, term) in walls {
        if !in_grammar(chk.ev.arena, term, spec, ctor, args) {
            return Err(fail("HIT.2", "a boundary outside the schema"));
        }
        chk.check(ctx, term, &self_ty, 0)?;
        values.push((face, chk.ev.eval(term, &env, 0)?));
    }
    for (index, &(face_a, ref a)) in values.iter().enumerate() {
        for &(face_b, ref b) in values.iter().skip(index + 1) {
            let both = chk.ev.arena.face_and(face_a, face_b);
            let overlap = chk.eval_face_in(ctx, both, 0)?;
            for assignment in overlap.branch_assignments() {
                let (mut x, mut y) = (a.clone(), b.clone());
                for (level, end) in assignment {
                    x = chk.ev.restrict(&x, level, end, 0)?;
                    y = chk.ev.restrict(&y, level, end, 0)?;
                }
                if !chk.ev.conv(levels, &self_ty, &x, &y, 0)? {
                    return Err(fail("GL.4", "two boundary walls disagree where they meet"));
                }
            }
        }
    }
    let ords = spec.params + args.len();
    Ok(walls
        .iter()
        .map(|&(face, term)| (face, wrap(chk.ev.arena, term, ords, dims)))
        .collect())
}

// ---------------------------------------------------------------------------
// Typing of constructors, eliminators and transport (HIT.2, HIT.5, TY.26)
// ---------------------------------------------------------------------------

pub(crate) fn synth_con(
    chk: &mut Checker,
    ctx: &mut Ctx,
    id: TermId,
    depth: u32,
) -> Result<(Rc<Val>, Rc<Val>), Failure> {
    let node = chk.ev.arena.node(id);
    let spec = spec(chk.ev, node.a)?;
    let c = spec
        .ctors
        .get(node.b as usize)
        .ok_or_else(|| fail("HIT.2", "no such constructor"))?
        .clone();
    let terms = items(chk.ev.arena, node.c)?;
    let dims = items(chk.ev.arena, node.d)?;
    if terms.len() != spec.params + c.args.len() || dims.len() != c.dims {
        return Err(fail("HIT.2", "wrong number of constructor arguments"));
    }
    let mut ty = spec.ty.clone();
    let mut values = Vec::with_capacity(terms.len());
    for &term in &terms[..spec.params] {
        let Val::Pi(domain, codomain) = &*ty else {
            return Err(internal("HIT: parameter telescope"));
        };
        let codomain = codomain.clone();
        chk.check(ctx, term, &domain.clone(), depth + 1)?;
        let value = chk.eval_in(ctx, term, depth + 1)?;
        ty = chk.ev.eval_closure(&codomain, value.clone(), depth + 1)?;
        values.push(value);
    }
    for (l, &term) in terms[spec.params..].iter().enumerate() {
        let expected = apply_wrapper(chk.ev, c.args[l].wrapper, &values, &[], depth + 1)?;
        chk.check(ctx, term, &expected, depth + 1)?;
        values.push(chk.eval_in(ctx, term, depth + 1)?);
    }
    for &dim in &dims {
        chk.eval_dim_in(ctx, dim, depth + 1)?;
    }
    let ty = Rc::new(Val::Hit {
        decl: node.a,
        params: values[..spec.params].to_vec(),
    });
    let value = chk.eval_in(ctx, id, depth + 1)?;
    Ok((ty, value))
}

pub(crate) fn synth_elim(
    chk: &mut Checker,
    ctx: &mut Ctx,
    id: TermId,
    depth: u32,
) -> Result<(Rc<Val>, Rc<Val>), Failure> {
    let node = chk.ev.arena.node(id);
    let (scrutinee_ty, scrutinee) = chk.synth(ctx, node.c, depth + 1)?;
    let Val::Hit { decl, params } = &*scrutinee_ty else {
        return Err(fail("HIT.5", "elimination of a value that is not in a HIT"));
    };
    let spec = spec(chk.ev, *decl)?;
    if params.len() != spec.params {
        return Err(fail("HIT.5", "elimination of a type former"));
    }
    ctx.push_ty(scrutinee_ty.clone());
    let motive_ok = chk.check_type(ctx, node.a, depth + 1);
    ctx.pop();
    motive_ok?;
    let motive = Closure {
        env: ctx.env(),
        body: node.a,
    };
    let cases = items(chk.ev.arena, node.b)?;
    if cases.len() != spec.ctors.len() {
        return Err(fail("HIT.5", "one case per constructor"));
    }
    let mut values = Vec::with_capacity(cases.len());
    for (ctor, &case) in cases.iter().enumerate() {
        let expected = case_type(chk, ctx, &spec, ctor, params, &motive, &values, depth + 1)?;
        chk.check(ctx, case, &expected, depth + 1)?;
        values.push(chk.eval_in(ctx, case, depth + 1)?);
    }
    let ty = chk.ev.eval_closure(&motive, scrutinee, depth + 1)?;
    let value = chk.eval_in(ctx, id, depth + 1)?;
    Ok((ty, value))
}

/// The scope of one case: the constructor's arguments with their induction
/// hypotheses, and the cases already checked.
struct Scope<'s> {
    spec: &'s HitSpec,
    ctor: usize,
    ords: Vec<Rc<Val>>,
    args: Vec<Rc<Val>>,
    ihs: Vec<Option<Rc<Val>>>,
    motive: &'s Closure,
    cases: &'s [Rc<Val>],
}

/// `Π a⃗. Π ih⃗. Cube` where the cube's boundary is the motive applied to the
/// boundary through the earlier cases (CHM: `f (c v r) = f (e(v, r))` on ∂r).
#[allow(clippy::too_many_arguments)]
fn case_type(
    chk: &mut Checker,
    ctx: &Ctx,
    spec: &HitSpec,
    ctor: usize,
    params: &[Rc<Val>],
    motive: &Closure,
    cases: &[Rc<Val>],
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let c = &spec.ctors[ctor];
    let ev = &mut *chk.ev;
    let mut levels = ctx.levels();
    let mut env = ctx.env();
    let mut domains = Vec::new();
    let mut scope = Scope {
        spec,
        ctor,
        ords: params.to_vec(),
        args: Vec::new(),
        ihs: vec![None; c.args.len()],
        motive,
        cases,
    };
    for arg in &c.args {
        let ty = apply_wrapper(ev, arg.wrapper, &scope.ords, &[], depth + 1)?;
        domains.push(ev.quote(levels, &ty, depth + 1)?);
        let value = neutral_typed(levels.ord, ty);
        env = env_cons_ord(value.clone(), &env);
        levels = Levels::new(levels.ord + 1, levels.dim);
        scope.args.push(value.clone());
        scope.ords.push(value);
    }
    for (l, arg) in c.args.iter().enumerate() {
        let ty = match arg.kind {
            ArgKind::Plain => continue,
            ArgKind::Rec => ev.eval_closure(motive, scope.args[l].clone(), depth + 1)?,
            ArgKind::RecPath(x, y) => {
                let dim = Dim::var(levels.dim as usize);
                let at = ev.apply_dim(&scope.args[l], dim, depth + 1)?;
                let body = ev.eval_closure(motive, at, depth + 1)?;
                let family = ev.quote(Levels::new(levels.ord, levels.dim + 1), &body, depth + 1)?;
                let (Some(left), Some(right)) = (&scope.ihs[x], &scope.ihs[y]) else {
                    return Err(internal("HIT: path argument before its endpoints"));
                };
                let (left, right) = (left.clone(), right.clone());
                let left = ev.quote(levels, &left, depth + 1)?;
                let right = ev.quote(levels, &right, depth + 1)?;
                let path = ev.arena.path(family, left, right);
                ev.eval(path, &env, depth + 1)?
            }
        };
        domains.push(ev.quote(levels, &ty, depth + 1)?);
        let value = neutral_typed(levels.ord, ty);
        env = env_cons_ord(value.clone(), &env);
        levels = Levels::new(levels.ord + 1, levels.dim);
        scope.ihs[l] = Some(value);
    }
    let mut term = cube(ev, &scope, levels, &[], c.dims, depth + 1)?;
    for &domain in domains.iter().rev() {
        term = ev.arena.pi(domain, term);
    }
    ev.eval(term, &ctx.env(), depth + 1)
}

/// The iterated path type over the remaining dimensions.
fn cube(
    ev: &mut Evaluator,
    scope: &Scope,
    levels: Levels,
    fixed: &[Dim],
    remaining: usize,
    depth: u32,
) -> Result<TermId, Failure> {
    check_depth(depth)?;
    let spec = scope.spec;
    if remaining == 0 {
        let con = make_con(
            ev,
            spec.decl,
            scope.ctor as u32,
            scope.ords.clone(),
            fixed.to_vec(),
            depth + 1,
        )?;
        let ty = ev.eval_closure(scope.motive, con, depth + 1)?;
        return ev.quote(levels, &ty, depth + 1);
    }
    let mut with = fixed.to_vec();
    with.push(Dim::var(levels.dim as usize));
    let inner = Levels::new(levels.ord, levels.dim + 1);
    let family = cube(ev, scope, inner, &with, remaining - 1, depth + 1)?;
    let mut sides = [0; 2];
    for (side, end) in sides.iter_mut().zip([Dim::zero(), Dim::one()]) {
        let mut at = fixed.to_vec();
        at.push(end);
        *side = face_of(ev, scope, levels, &at, remaining - 1, depth + 1)?;
    }
    Ok(ev.arena.path(family, sides[0], sides[1]))
}

/// `λ(remaining dims). F(c at the given dims)`.
fn face_of(
    ev: &mut Evaluator,
    scope: &Scope,
    levels: Levels,
    fixed: &[Dim],
    remaining: usize,
    depth: u32,
) -> Result<TermId, Failure> {
    check_depth(depth)?;
    if remaining == 0 {
        let spec = scope.spec;
        let con = make_con(
            ev,
            spec.decl,
            scope.ctor as u32,
            scope.ords.clone(),
            fixed.to_vec(),
            depth + 1,
        )?;
        let value = through_cases(ev, scope, &con, depth + 1)?;
        return ev.quote(levels, &value, depth + 1);
    }
    let mut with = fixed.to_vec();
    with.push(Dim::var(levels.dim as usize));
    let body = face_of(
        ev,
        scope,
        Levels::new(levels.ord, levels.dim + 1),
        &with,
        remaining - 1,
        depth + 1,
    )?;
    Ok(ev.arena.path_lam(body))
}

/// The eliminator on a boundary value: induction hypotheses for recursive
/// arguments, earlier cases for earlier constructors.
fn through_cases(
    ev: &mut Evaluator,
    scope: &Scope,
    value: &Rc<Val>,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let spec = scope.spec;
    match &**value {
        Val::Ne(neutral) => {
            if let Head::Var(level) = neutral.head {
                for (l, arg) in scope.args.iter().enumerate() {
                    let Val::Ne(own) = &**arg else { continue };
                    let (Head::Var(own_level), Some(ih)) = (&own.head, &scope.ihs[l]) else {
                        continue;
                    };
                    if *own_level != level {
                        continue;
                    }
                    match neutral.spine.as_slice() {
                        [] => return Ok(ih.clone()),
                        [Spine::PathApp { dim, .. }] => {
                            return ev.apply_dim(ih, dim.clone(), depth + 1);
                        }
                        _ => {}
                    }
                }
            }
            Err(fail("HIT.2", "a boundary outside the schema"))
        }
        Val::Con {
            decl,
            ctor,
            terms,
            dims,
        } if *decl == spec.decl && (*ctor as usize) < scope.cases.len() => {
            let inner = &spec.ctors[*ctor as usize];
            let mut result = scope.cases[*ctor as usize].clone();
            let sub = &terms[spec.params..];
            for arg in sub {
                result = ev.apply(&result, arg.clone(), depth + 1)?;
            }
            for (arg, value) in inner.args.iter().zip(sub) {
                if arg.kind != ArgKind::Plain {
                    let ih = through_cases(ev, scope, value, depth + 1)?;
                    result = ev.apply(&result, ih, depth + 1)?;
                }
            }
            for dim in dims {
                result = ev.apply_dim(&result, dim.clone(), depth + 1)?;
            }
            Ok(result)
        }
        _ => Err(fail("HIT.2", "a boundary outside the schema")),
    }
}

/// `trans^i A ψ a : A(1)` for `a : A(0)`, `A` constant on `ψ` (TY.26).
pub(crate) fn synth_htrans(
    chk: &mut Checker,
    ctx: &mut Ctx,
    id: TermId,
    depth: u32,
) -> Result<(Rc<Val>, Rc<Val>), Failure> {
    let node = chk.ev.arena.node(id);
    ctx.push_dim(Regime::Cubical)?;
    let family_ok = chk.check_type(ctx, node.a, depth + 1);
    ctx.pop();
    family_ok?;
    let family = Closure {
        env: ctx.env(),
        body: node.a,
    };
    let face = chk.eval_face_in(ctx, node.b, depth + 1)?;
    if face.has_order() {
        return Err(fail("TY.26", "htrans takes a cubical face"));
    }
    let start = chk.ev.eval_closure_dim(&family, Dim::zero(), depth + 1)?;
    chk.check(ctx, node.c, &start, depth + 1)?;
    let levels = ctx.levels();
    let fresh = Dim::var(levels.dim as usize);
    for assignment in face.branch_assignments() {
        let mut moving = chk.ev.eval_closure_dim(&family, fresh.clone(), depth + 1)?;
        let mut fixed = start.clone();
        for (level, end) in assignment {
            moving = chk.ev.restrict(&moving, level, end, depth + 1)?;
            fixed = chk.ev.restrict(&fixed, level, end, depth + 1)?;
        }
        let inner = Levels::new(levels.ord, levels.dim + 1);
        if !chk.ev.conv_type(inner, &moving, &fixed, depth + 1)? {
            return Err(fail(
                "TY.26",
                "the htrans family must be constant on its face",
            ));
        }
    }
    let end = chk.ev.eval_closure_dim(&family, Dim::one(), depth + 1)?;
    let value = chk.eval_in(ctx, id, depth + 1)?;
    Ok((end, value))
}

// ---------------------------------------------------------------------------
// Conversion (CV.18)
// ---------------------------------------------------------------------------

/// Compare two lists of HIT terms along the parameter telescope and the
/// argument types of a constructor (or only the parameters, for types).
fn conv_terms(
    ev: &mut Evaluator,
    levels: Levels,
    spec: &HitSpec,
    ctor: Option<usize>,
    a: &[Rc<Val>],
    b: &[Rc<Val>],
    depth: u32,
) -> Result<bool, Failure> {
    if a.len() != b.len() {
        return Ok(false);
    }
    let mut ty = spec.ty.clone();
    for (x, y) in a.iter().zip(b).take(spec.params) {
        let Val::Pi(domain, codomain) = &*ty else {
            return Err(internal("HIT: parameter telescope"));
        };
        let (domain, codomain) = (domain.clone(), codomain.clone());
        if !ev.conv(levels, &domain, x, y, depth + 1)? {
            return Ok(false);
        }
        ty = ev.eval_closure(&codomain, x.clone(), depth + 1)?;
    }
    let Some(ctor) = ctor else {
        return Ok(true);
    };
    for (l, arg) in spec.ctors[ctor].args.iter().enumerate() {
        let index = spec.params + l;
        let ty = apply_wrapper(ev, arg.wrapper, &a[..index], &[], depth + 1)?;
        if !ev.conv(levels, &ty, &a[index], &b[index], depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// HIT types are equal when their parameters are, in the telescope.
pub(crate) fn conv_type(
    ev: &mut Evaluator,
    levels: Levels,
    a: &Rc<Val>,
    b: &Rc<Val>,
    depth: u32,
) -> Result<bool, Failure> {
    let (
        Val::Hit {
            decl: d1,
            params: p1,
        },
        Val::Hit {
            decl: d2,
            params: p2,
        },
    ) = (&**a, &**b)
    else {
        return ev.compare_values(levels, a, b, depth + 1);
    };
    if d1 != d2 {
        return Ok(false);
    }
    let spec = spec(ev, *d1)?;
    conv_terms(ev, levels, &spec, None, p1, p2, depth + 1)
}

/// Elements of a HIT: constructors compare argument-wise at their types;
/// everything else (formal compositions, stuck forms) by normal form.
pub(crate) fn conv_value(
    ev: &mut Evaluator,
    levels: Levels,
    a: &Rc<Val>,
    b: &Rc<Val>,
    depth: u32,
) -> Result<bool, Failure> {
    if let (
        Val::Con {
            decl: d1,
            ctor: c1,
            terms: t1,
            dims: m1,
        },
        Val::Con {
            decl: d2,
            ctor: c2,
            terms: t2,
            dims: m2,
        },
    ) = (&**a, &**b)
    {
        if d1 != d2 || c1 != c2 || m1 != m2 {
            return Ok(false);
        }
        let spec = spec(ev, *d1)?;
        return conv_terms(ev, levels, &spec, Some(*c1 as usize), t1, t2, depth + 1);
    }
    ev.compare_values(levels, a, b, depth + 1)
}
