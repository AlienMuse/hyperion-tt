//! Bidirectional type checking over semantic values.

use std::rc::Rc;

use crate::arena::TermId;
use crate::core::{Failure, Kind, check_depth};
use crate::face::{Dim, Face, Formula, Solver};
use crate::value::{
    Closure, Env, Evaluator, Head, Levels, Neutral, Val, WallVal, env_cons_dim, neutral,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Regime {
    Cubical,
    Directed,
}

enum Entry {
    Ty(Rc<Val>),
    Dim(Regime),
}

pub(crate) struct Ctx {
    entries: Vec<Entry>,
    regime: Option<Regime>,
    /// Tope assumptions in scope, each tagged with the entry count at which it
    /// was pushed. They come from the faces of extension walls: a wall term is
    /// only ever used on its face, so the face may be assumed while checking
    /// it.
    assumptions: Vec<(usize, crate::value::Sort, crate::ext::Tope)>,
}

impl Ctx {
    pub(crate) fn new() -> Self {
        Self {
            entries: Vec::new(),
            regime: None,
            assumptions: Vec::new(),
        }
    }

    pub(crate) fn ord_levels(&self) -> u32 {
        self.entries
            .iter()
            .filter(|entry| matches!(entry, Entry::Ty(_)))
            .count() as u32
    }

    pub(crate) fn dim_levels(&self) -> u32 {
        self.entries
            .iter()
            .filter(|entry| matches!(entry, Entry::Dim(_)))
            .count() as u32
    }

    pub(crate) fn levels(&self) -> Levels {
        Levels::new(self.ord_levels(), self.dim_levels())
    }

    pub(crate) fn push_ty(&mut self, ty: Rc<Val>) {
        self.entries.push(Entry::Ty(ty));
    }

    pub(crate) fn push_dim(&mut self, regime: Regime) -> Result<(), Failure> {
        if self.regime.is_some_and(|existing| existing != regime) {
            return Err(Failure::new(
                Kind::IllScoped,
                "SC.0",
                "a context may bind only one interval sort",
            ));
        }
        self.regime = Some(regime);
        self.entries.push(Entry::Dim(regime));
        Ok(())
    }

    /// Assume a tope (absolute dimension-level coordinates) for the current
    /// scope. The assumption is dropped when the scope's entries are popped.
    pub(crate) fn push_assumption(&mut self, sort: crate::value::Sort, tope: crate::ext::Tope) {
        let mark = self.entries.len();
        self.assumptions.push((mark, sort, tope));
    }

    /// The conjunction of the shape tope assumptions in scope.
    pub(crate) fn shape_assumption(&self) -> crate::ext::Tope {
        let mut result = crate::ext::Tope::top();
        for (_, sort, tope) in &self.assumptions {
            if *sort == crate::value::Sort::Shape {
                result = result.and(tope);
            }
        }
        result
    }

    /// Drop the most recent tope assumption.
    pub(crate) fn pop_assumption(&mut self) {
        self.assumptions.pop();
    }

    /// The conjunction of the tope assumptions in scope.
    pub(crate) fn assumption_tope(&self) -> crate::ext::Tope {
        let mut result = crate::ext::Tope::top();
        for (_, sort, tope) in &self.assumptions {
            if *sort == crate::value::Sort::Dim {
                result = result.and(tope);
            }
        }
        result
    }

    /// The environment with the `arity` innermost ordinary binders starting at
    /// `base` replaced by the given shape arguments.
    pub(crate) fn env_with_shape(&self, base: u32, arity: u8, args: &[Rc<Val>]) -> Env {
        let mut env = None;
        let mut ord = 0u32;
        let mut dim = 0u32;
        for entry in &self.entries {
            match entry {
                Entry::Ty(ty) => {
                    let value = if ord >= base && ord < base + u32::from(arity) {
                        args[(ord - base) as usize].clone()
                    } else {
                        crate::value::neutral_typed(ord, ty.clone())
                    };
                    env = crate::value::env_cons_ord(value, &env);
                    ord += 1;
                }
                Entry::Dim(_) => {
                    env = env_cons_dim(Dim::var(dim as usize), &env);
                    dim += 1;
                }
            }
        }
        env
    }

    pub(crate) fn pop(&mut self) {
        self.entries.pop();
        while let Some((mark, _, _)) = self.assumptions.last() {
            if *mark > self.entries.len() {
                self.assumptions.pop();
            } else {
                break;
            }
        }
        self.regime = None;
        for entry in self.entries.iter().rev() {
            if let Entry::Dim(regime) = entry {
                self.regime = Some(*regime);
                break;
            }
        }
    }

    pub(crate) fn env(&self) -> Env {
        let mut env = None;
        let mut ord = 0u32;
        let mut dim = 0u32;
        for entry in &self.entries {
            match entry {
                Entry::Ty(ty) => {
                    env = crate::value::env_cons_ord(
                        crate::value::neutral_typed(ord, ty.clone()),
                        &env,
                    );
                    ord += 1;
                }
                Entry::Dim(_) => {
                    env = env_cons_dim(Dim::var(dim as usize), &env);
                    dim += 1;
                }
            }
        }
        env
    }

    fn ty(&self, index: u32) -> Option<Rc<Val>> {
        let mut seen = 0;
        for entry in self.entries.iter().rev() {
            if let Entry::Ty(ty) = entry {
                if seen == index {
                    return Some(ty.clone());
                }
                seen += 1;
            }
        }
        None
    }

    fn val(&self, index: u32) -> Option<Rc<Val>> {
        let ord = self.ord_levels();
        let level = ord.checked_sub(1)?.checked_sub(index)?;
        let ty = self.ty(index)?;
        Some(crate::value::neutral_typed(level, ty))
    }
}

pub(crate) struct Checker<'a, 'b> {
    pub(crate) ev: &'b mut Evaluator<'a>,
}

impl<'a, 'b> Checker<'a, 'b> {
    pub(crate) fn new(ev: &'b mut Evaluator<'a>) -> Self {
        Self { ev }
    }

    /// Check the type of an opaque declaration.
    pub(crate) fn check_opaque(&mut self, ty: TermId) -> Result<Rc<Val>, Failure> {
        let mut ctx = Ctx::new();
        let (_, type_value) = self.check_type(&mut ctx, ty, 0)?;
        Ok(type_value)
    }

    /// Check one declaration in the empty context.
    pub(crate) fn check_decl(
        &mut self,
        ty: TermId,
        body: TermId,
    ) -> Result<(Rc<Val>, Rc<Val>), Failure> {
        let mut ctx = Ctx::new();
        let (_, type_value) = self.check_type(&mut ctx, ty, 0)?;
        self.check(&mut ctx, body, &type_value, 0)?;
        let value = self.ev.eval(body, &ctx.env(), 0)?;
        Ok((type_value, value))
    }

    pub(crate) fn eval_in(
        &mut self,
        ctx: &Ctx,
        id: TermId,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        self.ev.eval(id, &ctx.env(), depth)
    }

    pub(crate) fn eval_face_in(
        &mut self,
        ctx: &Ctx,
        id: TermId,
        depth: u32,
    ) -> Result<Face, Failure> {
        let dims = ctx.dim_levels() as usize;
        let formula = self.face_formula(ctx, id, depth + 1)?;
        let mut solver = Solver::new(1_000_000);
        solver.compile(&formula, dims, 0)
    }

    fn face_formula(&mut self, ctx: &Ctx, id: TermId, depth: u32) -> Result<Formula, Failure> {
        check_depth(depth)?;
        self.ev.budget.spend(1)?;
        let node = self.ev.arena.node(id);
        match node.tag {
            crate::arena::Tag::FaceTop => Ok(Formula::Top),
            crate::arena::Tag::FaceBot => Ok(Formula::Bottom),
            crate::arena::Tag::FaceEq => {
                let level = ctx.dim_levels().checked_sub(1 + node.a).ok_or_else(|| {
                    Failure::new(Kind::IllScoped, "SC.1", "face variable out of scope")
                })?;
                Ok(Formula::Endpoint(level as usize, node.b != 0))
            }
            crate::arena::Tag::FaceAnd => {
                let a = self.face_formula(ctx, node.a, depth + 1)?;
                let b = self.face_formula(ctx, node.b, depth + 1)?;
                Ok(Formula::And(Box::new(a), Box::new(b)))
            }
            crate::arena::Tag::FaceOr => {
                let a = self.face_formula(ctx, node.a, depth + 1)?;
                let b = self.face_formula(ctx, node.b, depth + 1)?;
                Ok(Formula::Or(Box::new(a), Box::new(b)))
            }
            crate::arena::Tag::FaceNot => {
                let a = self.face_formula(ctx, node.a, depth + 1)?;
                Ok(Formula::Not(Box::new(a)))
            }
            _ => Err(Failure::new(Kind::IllTyped, "KN.3", "not a face term")),
        }
    }

    pub(crate) fn eval_dim_in(
        &mut self,
        ctx: &Ctx,
        id: TermId,
        depth: u32,
    ) -> Result<Dim, Failure> {
        self.ev.eval_dim(id, &ctx.env(), depth)
    }

    /// The four-field equivalence type between two types.
    ///
    /// In the surrounding ordinary context:
    /// ```text
    /// Equiv T B = Σ(f : T → B). Σ(g : B → T).
    ///   Σ(η : (t:T) → Path T (g (f t)) t).
    ///   Σ(ε : (a:B) → Path B (f (g a)) a)
    /// ```
    /// Dimension variables are shifted under the generated path binders.
    fn equiv_type_term(&mut self, ty: TermId, base: TermId, depth: u32) -> Result<TermId, Failure> {
        let arena = &mut *self.ev.arena;
        let base_under_one = arena.shift(base, 0, 1, depth + 1)?;
        let f_ty = arena.pi(ty, base_under_one);

        let base_one = arena.shift(base, 0, 1, depth + 1)?;
        let ty_two = arena.shift(ty, 0, 2, depth + 1)?;
        let g_ty = arena.pi(base_one, ty_two);

        let t_var = arena.var(0);
        let g_var = arena.var(1);
        let f_var = arena.var(2);
        let f_applied = arena.app(f_var, t_var);
        let eta_left = arena.app(g_var, f_applied);
        let ty_three = arena.shift(ty, 0, 3, depth + 1)?;
        let eta_family = arena.shift_dim(ty_three, 0, 1, depth + 1)?;
        let eta_path = arena.path(eta_family, eta_left, t_var);
        let eta_ty = arena.pi(ty_two, eta_path);

        let base_three = arena.shift(base, 0, 3, depth + 1)?;
        let eps_family = arena.shift_dim(base_three, 0, 1, depth + 1)?;
        let f_three = arena.var(3);
        let g_two = arena.var(2);
        let a_var = arena.var(0);
        let g_applied = arena.app(g_two, a_var);
        let eps_left = arena.app(f_three, g_applied);
        let eps_path = arena.path(eps_family, eps_left, a_var);
        let eps_ty = arena.pi(base_three, eps_path);

        let inner = arena.sigma(eta_ty, eps_ty);
        let inner = arena.sigma(g_ty, inner);
        Ok(arena.sigma(f_ty, inner))
    }

    pub(crate) fn check_type(
        &mut self,
        ctx: &mut Ctx,
        id: TermId,
        depth: u32,
    ) -> Result<(u32, Rc<Val>), Failure> {
        // GL.3 in type position. A system split has no synthesised type — the
        // checking rule below needs an expected one — but a *type* position
        // supplies its own expectation: both branches have to be types, and the
        // split then lives at the larger level. Demanding each branch be a type
        // in the whole context is stronger than CCHM, which only asks for it on
        // the branch's own face; it is what the universe wall of a two-sided
        // `Glue` needs, and it keeps the rule independent of the ambient face.
        if self.ev.arena.node(id).tag == crate::arena::Tag::FSplit {
            check_depth(depth)?;
            self.ev.budget.spend(1)?;
            let node = self.ev.arena.node(id);
            let (left, _) = self.check_type(ctx, node.a, depth + 1)?;
            let (right, _) = self.check_type(ctx, node.b, depth + 1)?;
            let value = self.eval_in(ctx, id, depth + 1)?;
            return Ok((left.max(right), value));
        }
        let (ty, value) = self.synth(ctx, id, depth)?;
        match &*ty {
            Val::Univ(level) => Ok((*level, value)),
            _ => Err(Failure::new(Kind::IllTyped, "TY.0", "expected a type")),
        }
    }

    pub(crate) fn synth(
        &mut self,
        ctx: &mut Ctx,
        id: TermId,
        depth: u32,
    ) -> Result<(Rc<Val>, Rc<Val>), Failure> {
        check_depth(depth)?;
        self.ev.budget.spend(1)?;
        let node = self.ev.arena.node(id);
        match node.tag {
            crate::arena::Tag::FSplit => Err(Failure::new(
                Kind::IllTyped,
                "GL.3",
                "a system split needs an expected type",
            )),
            crate::arena::Tag::Var => {
                let ty = ctx.ty(node.a).ok_or_else(|| {
                    Failure::new(
                        Kind::IllScoped,
                        "SC.1",
                        format!("variable #{} is unbound", node.a),
                    )
                })?;
                let value = ctx.val(node.a).ok_or_else(|| {
                    Failure::new(
                        Kind::IllScoped,
                        "SC.1",
                        format!("variable #{} has no value", node.a),
                    )
                })?;
                Ok((ty, value))
            }
            crate::arena::Tag::Global if crate::hit::is_pending(self.ev, node.a) => {
                let ty = crate::hit::spec(self.ev, node.a)?.ty.clone();
                Ok((ty, crate::hit::former(node.a)))
            }
            crate::arena::Tag::Con => crate::hit::synth_con(self, ctx, id, depth + 1),
            crate::arena::Tag::HitElim => crate::hit::synth_elim(self, ctx, id, depth + 1),
            crate::arena::Tag::HTrans => crate::hit::synth_htrans(self, ctx, id, depth + 1),
            crate::arena::Tag::Data | crate::arena::Tag::Ctor | crate::arena::Tag::HParam => Err(
                Failure::new(Kind::IllTyped, "HIT.0", "a declaration body inside a term"),
            ),
            crate::arena::Tag::Global => {
                let global = self.ev.globals.get(node.a as usize).ok_or_else(|| {
                    Failure::new(
                        Kind::IllScoped,
                        "SC.2",
                        format!("global {} is forward-referenced", node.a),
                    )
                })?;
                let ty = global.ty.clone();
                let value = match &global.value {
                    Some(value) => value.clone(),
                    None => Rc::new(Val::Ne(Neutral {
                        head: Head::Global(node.a),
                        spine: Vec::new(),
                        ty: Some(ty.clone()),
                    })),
                };
                Ok((ty, value))
            }
            crate::arena::Tag::Univ => {
                let next = node.a.checked_add(1).ok_or_else(|| {
                    Failure::new(Kind::IllTyped, "TY.3", "universe level overflow")
                })?;
                Ok((Rc::new(Val::Univ(next)), Rc::new(Val::Univ(node.a))))
            }
            crate::arena::Tag::Pi => {
                let (k1, domain) = self.check_type(ctx, node.a, depth + 1)?;
                ctx.push_ty(domain.clone());
                let codomain = self.check_type(ctx, node.b, depth + 1);
                ctx.pop();
                let (k2, _) = codomain?;
                let level = k1.max(k2);
                let value = Rc::new(Val::Pi(
                    domain,
                    Closure {
                        env: ctx.env(),
                        body: node.b,
                    },
                ));
                Ok((Rc::new(Val::Univ(level)), value))
            }
            crate::arena::Tag::Sigma => {
                let (k1, first) = self.check_type(ctx, node.a, depth + 1)?;
                ctx.push_ty(first.clone());
                let second = self.check_type(ctx, node.b, depth + 1);
                ctx.pop();
                let (k2, _) = second?;
                let level = k1.max(k2);
                let value = Rc::new(Val::Sigma(
                    first,
                    Closure {
                        env: ctx.env(),
                        body: node.b,
                    },
                ));
                Ok((Rc::new(Val::Univ(level)), value))
            }
            crate::arena::Tag::PathP => {
                ctx.push_dim(Regime::Cubical)?;
                let family = self.check_type(ctx, node.a, depth + 1);
                ctx.pop();
                let (level, _) = family?;
                let closure = Closure {
                    env: ctx.env(),
                    body: node.a,
                };
                let left_ty = self.ev.eval_closure_dim(&closure, Dim::zero(), depth + 1)?;
                self.check(ctx, node.b, &left_ty, depth + 1)?;
                let right_ty = self.ev.eval_closure_dim(&closure, Dim::one(), depth + 1)?;
                self.check(ctx, node.c, &right_ty, depth + 1)?;
                let left = self.eval_in(ctx, node.b, depth + 1)?;
                let right = self.eval_in(ctx, node.c, depth + 1)?;
                Ok((
                    Rc::new(Val::Univ(level)),
                    Rc::new(Val::Path(closure, left, right)),
                ))
            }
            crate::arena::Tag::PathLam => Err(Failure::new(
                Kind::IllTyped,
                "TY.5",
                "path abstraction needs an expected path type",
            )),
            crate::arena::Tag::PathApp => {
                let (path_ty, path_value) = self.synth(ctx, node.a, depth + 1)?;
                match &*path_ty {
                    Val::Path(family, _, _) => {
                        let dim = self.eval_dim_in(ctx, node.b, depth + 1)?;
                        let ty = self.ev.eval_closure_dim(family, dim.clone(), depth + 1)?;
                        let value = self.ev.apply_dim(&path_value, dim, depth + 1)?;
                        let value = crate::value::annotate_neutral(value, ty.clone());
                        Ok((ty, value))
                    }
                    _ => Err(Failure::new(
                        Kind::IllTyped,
                        "TY.16",
                        "path application of a non-path",
                    )),
                }
            }
            crate::arena::Tag::Lam => Err(Failure::new(
                Kind::IllTyped,
                "TY.5",
                "lambda needs an expected function type; annotate it",
            )),
            crate::arena::Tag::App => {
                let (function_ty, function_value) = self.synth(ctx, node.a, depth + 1)?;
                let (domain, codomain) = match &*function_ty {
                    Val::Pi(domain, codomain) => (domain.clone(), codomain.clone()),
                    _ => {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "TY.6",
                            "application of a non-function",
                        ));
                    }
                };
                self.check(ctx, node.b, &domain, depth + 1)?;
                let argument = self.eval_in(ctx, node.b, depth + 1)?;
                let result_ty = self
                    .ev
                    .eval_closure(&codomain, argument.clone(), depth + 1)?;
                let value =
                    self.ev
                        .apply_typed(&function_value, argument, domain.clone(), depth + 1)?;
                let value = crate::value::annotate_neutral(value, result_ty.clone());
                Ok((result_ty, value))
            }
            crate::arena::Tag::Pair => Err(Failure::new(
                Kind::IllTyped,
                "TY.8",
                "pair needs an expected sigma type; annotate it",
            )),
            crate::arena::Tag::Fst => {
                let (pair_ty, pair_value) = self.synth(ctx, node.a, depth + 1)?;
                match &*pair_ty {
                    Val::Sigma(first, _) => {
                        let value = self.ev.do_fst(&pair_value, depth + 1)?;
                        let value = crate::value::annotate_neutral(value, first.clone());
                        Ok((first.clone(), value))
                    }
                    _ => Err(Failure::new(Kind::IllTyped, "TY.9", "fst of a non-pair")),
                }
            }
            crate::arena::Tag::Snd => {
                let (pair_ty, pair_value) = self.synth(ctx, node.a, depth + 1)?;
                match &*pair_ty {
                    Val::Sigma(_, second) => {
                        let first = self.ev.do_fst(&pair_value, depth + 1)?;
                        let ty = self.ev.eval_closure(second, first, depth + 1)?;
                        let value = self.ev.do_snd(&pair_value, depth + 1)?;
                        let value = crate::value::annotate_neutral(value, ty.clone());
                        Ok((ty, value))
                    }
                    _ => Err(Failure::new(Kind::IllTyped, "TY.10", "snd of a non-pair")),
                }
            }
            crate::arena::Tag::Bool => Ok((Rc::new(Val::Univ(0)), Rc::new(Val::Bool))),
            crate::arena::Tag::True => Ok((Rc::new(Val::Bool), Rc::new(Val::True))),
            crate::arena::Tag::False => Ok((Rc::new(Val::Bool), Rc::new(Val::False))),
            crate::arena::Tag::Nat => Ok((Rc::new(Val::Univ(0)), Rc::new(Val::Nat))),
            crate::arena::Tag::Zero => Ok((Rc::new(Val::Nat), Rc::new(Val::Zero))),
            crate::arena::Tag::Suc => {
                self.check(ctx, node.a, &Rc::new(Val::Nat), depth + 1)?;
                let predecessor = self.eval_in(ctx, node.a, depth + 1)?;
                Ok((Rc::new(Val::Nat), Rc::new(Val::Suc(predecessor))))
            }
            crate::arena::Tag::BoolElim => {
                ctx.push_ty(Rc::new(Val::Bool));
                let motive = self.check_type(ctx, node.a, depth + 1);
                ctx.pop();
                motive?;
                let codomain = Closure {
                    env: ctx.env(),
                    body: node.a,
                };
                let yes_ty = self
                    .ev
                    .eval_closure(&codomain, Rc::new(Val::True), depth + 1)?;
                self.check(ctx, node.b, &yes_ty, depth + 1)?;
                let no_ty = self
                    .ev
                    .eval_closure(&codomain, Rc::new(Val::False), depth + 1)?;
                self.check(ctx, node.c, &no_ty, depth + 1)?;
                self.check(ctx, node.d, &Rc::new(Val::Bool), depth + 1)?;
                let at = self.eval_in(ctx, node.d, depth + 1)?;
                let result_ty = self.ev.eval_closure(&codomain, at.clone(), depth + 1)?;
                let value = if let Val::True = &*at {
                    self.eval_in(ctx, node.b, depth + 1)?
                } else if let Val::False = &*at {
                    self.eval_in(ctx, node.c, depth + 1)?
                } else {
                    self.ev.eval(id, &ctx.env(), depth + 1)?
                };
                Ok((result_ty, value))
            }
            crate::arena::Tag::NatElim => {
                ctx.push_ty(Rc::new(Val::Nat));
                let motive = self.check_type(ctx, node.a, depth + 1);
                ctx.pop();
                motive?;
                let codomain = Closure {
                    env: ctx.env(),
                    body: node.a,
                };
                let zero_ty = self
                    .ev
                    .eval_closure(&codomain, Rc::new(Val::Zero), depth + 1)?;
                self.check(ctx, node.b, &zero_ty, depth + 1)?;
                let binder = self.ev.arena.var(0);
                let suc_binder = self.ev.arena.suc(binder);
                let motive_at_suc = self.ev.arena.subst_at(node.a, 0, suc_binder, depth + 1)?;
                let step_body = self.ev.arena.pi(node.a, motive_at_suc);
                let nat = self.ev.arena.nat();
                let step_type_term = self.ev.arena.pi(nat, step_body);
                let step_ty = self.eval_in(ctx, step_type_term, depth + 1)?;
                self.check(ctx, node.c, &step_ty, depth + 1)?;
                self.check(ctx, node.d, &Rc::new(Val::Nat), depth + 1)?;
                let at = self.eval_in(ctx, node.d, depth + 1)?;
                let result_ty = self.ev.eval_closure(&codomain, at, depth + 1)?;
                let value = self.ev.eval(id, &ctx.env(), depth + 1)?;
                Ok((result_ty, value))
            }
            crate::arena::Tag::Ann => {
                let (_, annotated) = self.check_type(ctx, node.b, depth + 1)?;
                self.check(ctx, node.a, &annotated, depth + 1)?;
                let value = self.eval_in(ctx, node.a, depth + 1)?;
                Ok((annotated, value))
            }
            crate::arena::Tag::Comp => {
                ctx.push_dim(Regime::Cubical)?;
                let family = self.check_type(ctx, node.a, depth + 1);
                ctx.pop();
                family?;
                let closure = Closure {
                    env: ctx.env(),
                    body: node.a,
                };
                let a0 = self.ev.eval_closure_dim(&closure, Dim::zero(), depth + 1)?;
                let a1 = self.ev.eval_closure_dim(&closure, Dim::one(), depth + 1)?;
                self.check(ctx, node.b, &a0, depth + 1)?;
                let base_value = self.eval_in(ctx, node.b, depth + 1)?;
                let outer = ctx.env();
                let mut system = Vec::new();
                ctx.push_dim(Regime::Cubical)?;
                let dim_level = ctx.dim_levels() - 1;
                let a_at =
                    self.ev
                        .eval_closure_dim(&closure, Dim::var(dim_level as usize), depth + 1)?;
                let mut cursor = node.c;
                loop {
                    let wall = self.ev.arena.node(cursor);
                    match wall.tag {
                        crate::arena::Tag::WallsEmpty => break,
                        crate::arena::Tag::Wall => {
                            let face = self.eval_face_in(ctx, wall.a, depth + 1)?;
                            // A wall is a partial element: it only has to inhabit
                            // the family where its face holds. Each branch of the
                            // face restricts the family by the branch's endpoint
                            // assignment; checking the term against the restricted
                            // family is stronger than the branch-local condition
                            // and therefore sound.
                            if face.has_order() {
                                return Err(Failure::new(
                                    Kind::Inconclusive,
                                    "KN.3",
                                    "wall face-restricted check over an order atom",
                                ));
                            }
                            for assignment in face.branch_assignments() {
                                let mut ty = a_at.clone();
                                for (level, end) in assignment {
                                    ty = self.ev.restrict(&ty, level, end, depth + 1)?;
                                }
                                self.check(ctx, wall.b, &ty, depth + 1)?;
                            }
                            system.push(crate::value::WallVal {
                                face: Closure {
                                    env: outer.clone(),
                                    body: wall.a,
                                },
                                term: Closure {
                                    env: outer.clone(),
                                    body: wall.b,
                                },
                            });
                            cursor = wall.c;
                        }
                        _ => {
                            return Err(Failure::new(
                                Kind::IllTyped,
                                "KN.2",
                                "malformed wall list",
                            ));
                        }
                    }
                }
                ctx.pop();
                // Faces without `i`, agreement with the base, and agreement of
                // overlapping walls (TY.25, TY.18, GL.4).
                crate::fsplit::check_system(self.ev, &closure, &base_value, &system, depth + 1)?;
                let value = self.ev.eval(id, &ctx.env(), depth + 1)?;
                Ok((a1, value))
            }
            crate::arena::Tag::Glue => {
                let face = self.eval_face_in(ctx, node.a, depth + 1)?;
                let (k1, ty_value) = self.check_type(ctx, node.b, depth + 1)?;
                let (k2, base_value) = self.check_type(ctx, node.c, depth + 1)?;
                let level = k1.max(k2);

                // Preferred path: the paper equivalence `Σ(f). isEquiv f`.
                let paper_term = crate::kan::equiv_type(self.ev.arena, node.b, node.c)?;
                let paper_type = self.eval_in(ctx, paper_term, depth + 1)?;
                if self.check(ctx, node.d, &paper_type, depth + 1).is_ok() {
                    let equiv = self.eval_in(ctx, node.d, depth + 1)?;
                    let forward = self.ev.do_fst(&equiv, depth + 1)?;
                    let is_equiv = self.ev.do_snd(&equiv, depth + 1)?;
                    let base_constant =
                        !self
                            .ev
                            .mentions_any_dim(node.c, ctx.dim_levels(), depth + 1)?;
                    let value = Rc::new(Val::Glue {
                        face,
                        ty: ty_value,
                        base: base_value,
                        fwd: forward,
                        inv: None,
                        eta: None,
                        eps: None,
                        is_equiv: Some(is_equiv),
                        base_constant,
                    });
                    return Ok((Rc::new(Val::Univ(level)), value));
                }

                // Legacy path: a four-field equivalence with homotopies.
                let four_term = self.equiv_type_term(node.b, node.c, depth + 1)?;
                let four_type = self.eval_in(ctx, four_term, depth + 1)?;
                if self.check(ctx, node.d, &four_type, depth + 1).is_ok() {
                    let equiv = self.eval_in(ctx, node.d, depth + 1)?;
                    let parts = self.ev.split_equiv(&equiv, depth + 1)?;
                    let base_constant =
                        !self
                            .ev
                            .mentions_any_dim(node.c, ctx.dim_levels(), depth + 1)?;
                    let value = Rc::new(Val::Glue {
                        face,
                        ty: ty_value,
                        base: base_value,
                        fwd: parts.forward,
                        inv: parts.inverse,
                        eta: parts.eta,
                        eps: parts.eps,
                        is_equiv: parts.is_equiv,
                        base_constant,
                    });
                    return Ok((Rc::new(Val::Univ(level)), value));
                }

                // Legacy path: a two-field strict isomorphism.
                let base_shift = self.ev.arena.shift(node.c, 0, 1, depth + 1)?;
                let ty_shift = self.ev.arena.shift(node.b, 0, 1, depth + 1)?;
                let forward_type = self.ev.arena.pi(node.b, base_shift);
                let inverse_type = self.ev.arena.pi(node.c, ty_shift);
                let equiv_type_term = self.ev.arena.sigma(forward_type, inverse_type);
                let equiv_type = self.eval_in(ctx, equiv_type_term, depth + 1)?;
                self.check(ctx, node.d, &equiv_type, depth + 1)
                    .map_err(|_| {
                        Failure::new(
                            Kind::IllTyped,
                            "TY.19",
                            "glue equivalence is neither a four-field equivalence \
                             nor a two-field isomorphism",
                        )
                    })?;
                let equiv = self.eval_in(ctx, node.d, depth + 1)?;
                let forward = self.ev.do_fst(&equiv, depth + 1)?;
                let inverse = self.ev.do_snd(&equiv, depth + 1)?;

                ctx.push_ty(ty_value.clone());
                let level_t = ctx.ord_levels() - 1;
                let fresh = neutral(level_t);
                let forward_fresh = self.ev.apply(&forward, fresh.clone(), depth + 1)?;
                let back = self.ev.apply(&inverse, forward_fresh, depth + 1)?;
                let inner_levels = ctx.levels();
                let law = self
                    .ev
                    .conv(inner_levels, &ty_value, &back, &fresh, depth + 1);
                ctx.pop();
                if !law? {
                    return Err(Failure::new(
                        Kind::IllTyped,
                        "TY.19",
                        "glue equivalence is not a strict inverse on the partial type",
                    ));
                }

                ctx.push_ty(base_value.clone());
                let level_b = ctx.ord_levels() - 1;
                let fresh = neutral(level_b);
                let inverse_fresh = self.ev.apply(&inverse, fresh.clone(), depth + 1)?;
                let forth = self.ev.apply(&forward, inverse_fresh, depth + 1)?;
                let inner_levels = ctx.levels();
                let law = self
                    .ev
                    .conv(inner_levels, &base_value, &forth, &fresh, depth + 1);
                ctx.pop();
                if !law? {
                    return Err(Failure::new(
                        Kind::IllTyped,
                        "TY.19",
                        "glue equivalence is not a strict inverse on the base type",
                    ));
                }

                let base_constant =
                    !self
                        .ev
                        .mentions_any_dim(node.c, ctx.dim_levels(), depth + 1)?;
                let value = Rc::new(Val::Glue {
                    face,
                    ty: ty_value,
                    base: base_value,
                    fwd: forward,
                    inv: Some(inverse),
                    eta: None,
                    eps: None,
                    is_equiv: None,
                    base_constant,
                });
                Ok((Rc::new(Val::Univ(level)), value))
            }
            crate::arena::Tag::GlueElem => Err(Failure::new(
                Kind::IllTyped,
                "TY.20",
                "glue element needs an expected glue type",
            )),
            crate::arena::Tag::Unglue => {
                let (glue_ty, glue_value) = self.synth(ctx, node.a, depth + 1)?;
                match &*glue_ty {
                    Val::Glue {
                        face, base, fwd, ..
                    } => {
                        let value = if face.is_top() {
                            let subject = if let Val::GlueElem { term, .. } = &*glue_value {
                                term.clone()
                            } else {
                                glue_value.clone()
                            };
                            self.ev.apply(fwd, subject, depth + 1)?
                        } else if face.is_bottom() {
                            if let Val::GlueElem { base: inner, .. } = &*glue_value {
                                inner.clone()
                            } else {
                                glue_value.clone()
                            }
                        } else if let Val::GlueElem { base: inner, .. } = &*glue_value {
                            inner.clone()
                        } else {
                            Rc::new(Val::Unglue(glue_value))
                        };
                        Ok((base.clone(), value))
                    }
                    _ => Err(Failure::new(
                        Kind::IllTyped,
                        "TY.21",
                        "unglue of a non-glue value",
                    )),
                }
            }
            crate::arena::Tag::Two => Ok((Rc::new(Val::Univ(0)), Rc::new(Val::Two))),
            crate::arena::Tag::Two0 => Ok((Rc::new(Val::Two), Rc::new(Val::Two0))),
            crate::arena::Tag::Two1 => Ok((Rc::new(Val::Two), Rc::new(Val::Two1))),
            crate::arena::Tag::Vertex => {
                self.eval_dim_in(ctx, node.a, depth + 1)?;
                let value = self.eval_in(ctx, id, depth + 1)?;
                Ok((Rc::new(Val::Two), value))
            }
            crate::arena::Tag::TwoElim => {
                ctx.push_ty(Rc::new(Val::Two));
                let motive = self.check_type(ctx, node.a, depth + 1);
                ctx.pop();
                motive?;
                let codomain = Closure {
                    env: ctx.env(),
                    body: node.a,
                };
                let case0 = self
                    .ev
                    .eval_closure(&codomain, Rc::new(Val::Two0), depth + 1)?;
                self.check(ctx, node.b, &case0, depth + 1)?;
                let case1 = self
                    .ev
                    .eval_closure(&codomain, Rc::new(Val::Two1), depth + 1)?;
                self.check(ctx, node.c, &case1, depth + 1)?;
                self.check(ctx, node.d, &Rc::new(Val::Two), depth + 1)?;
                let at = self.eval_in(ctx, node.d, depth + 1)?;
                let result_ty = self.ev.eval_closure(&codomain, at, depth + 1)?;
                let value = self.ev.eval(id, &ctx.env(), depth + 1)?;
                Ok((result_ty, value))
            }
            crate::arena::Tag::Le => {
                self.check(ctx, node.a, &Rc::new(Val::Two), depth + 1)?;
                self.check(ctx, node.b, &Rc::new(Val::Two), depth + 1)?;
                let a = self.eval_in(ctx, node.a, depth + 1)?;
                let b = self.eval_in(ctx, node.b, depth + 1)?;
                Ok((Rc::new(Val::Univ(0)), Rc::new(Val::Le(a, b))))
            }
            crate::arena::Tag::Empty => Ok((Rc::new(Val::Univ(0)), Rc::new(Val::Empty))),
            crate::arena::Tag::EmptyElim => {
                let (_, ty) = self.check_type(ctx, node.a, depth + 1)?;
                self.check(ctx, node.b, &Rc::new(Val::Empty), depth + 1)?;
                let proof = self.eval_in(ctx, node.b, depth + 1)?;
                Ok((ty.clone(), Rc::new(Val::EmptyElim(ty, proof))))
            }
            crate::arena::Tag::Hom => {
                let (level, ty) = self.check_type(ctx, node.a, depth + 1)?;
                self.check(ctx, node.b, &ty, depth + 1)?;
                self.check(ctx, node.c, &ty, depth + 1)?;
                let value = self.eval_in(ctx, id, depth + 1)?;
                Ok((Rc::new(Val::Univ(level)), value))
            }
            crate::arena::Tag::HomLam => Err(Failure::new(
                Kind::IllTyped,
                "TY.24",
                "hom abstraction needs an expected hom type",
            )),
            crate::arena::Tag::HomApp => {
                let (hom_ty, hom_value) = self.synth(ctx, node.a, depth + 1)?;
                match &*hom_ty {
                    Val::Ext {
                        arity: 1, family, ..
                    } => {
                        let dim = self.eval_dim_in(ctx, node.b, depth + 1)?;
                        let ty = self.ev.eval_closure_dim(family, dim.clone(), depth + 1)?;
                        let value =
                            self.ev
                                .apply_ext(&hom_value, Some(&hom_ty), vec![dim], depth + 1)?;
                        Ok((ty, value))
                    }
                    _ => Err(Failure::new(
                        Kind::IllTyped,
                        "TY.22",
                        "hom application of a non-hom",
                    )),
                }
            }
            // `Ext(Δ, φ, A, walls)`: the family and every wall live in the
            // context of Δ's `arity` directed dimensions. Each wall term only
            // has to inhabit the family where its tope holds; as with `comp`
            // walls, each DNF branch restricts the family by the endpoints the
            // branch pins in, which is stronger and therefore sound.
            crate::arena::Tag::Ext => {
                let arity = node.a;
                if arity > 3 {
                    return Err(Failure::new(
                        Kind::ResourceLimit,
                        "EX.8",
                        "extension arity above three",
                    ));
                }
                let shape = arity as u8;
                let start = ctx.dim_levels();
                let outer = ctx.env();
                for _ in 0..arity {
                    ctx.push_dim(Regime::Directed)?;
                }
                let result = (|| -> Result<u32, Failure> {
                    let phi = crate::ext::eval_tope(
                        self.ev,
                        node.b,
                        &ctx.env(),
                        start,
                        shape,
                        depth + 1,
                    )?;
                    if !phi.within(shape) {
                        return Err(Failure::new(
                            Kind::IllScoped,
                            "SC.0",
                            "tope atom outside the shape",
                        ));
                    }
                    let (level, family_value) = self.check_type(ctx, node.c, depth + 1)?;
                    let mut cursor = node.d;
                    loop {
                        let wall = self.ev.arena.node(cursor);
                        match wall.tag {
                            crate::arena::Tag::WallsEmpty => break,
                            crate::arena::Tag::Wall => {
                                let face = crate::ext::eval_tope(
                                    self.ev,
                                    wall.a,
                                    &ctx.env(),
                                    start,
                                    shape,
                                    depth + 1,
                                )?;
                                if !face.within(shape) {
                                    return Err(Failure::new(
                                        Kind::IllScoped,
                                        "SC.0",
                                        "tope atom outside the shape",
                                    ));
                                }
                                if !face.implies(&phi) {
                                    return Err(Failure::new(
                                        Kind::IllTyped,
                                        "EX.3",
                                        "extension wall lies outside the shape",
                                    ));
                                }
                                let identifications = face.branch_identifications();
                                for (index, assignment) in
                                    face.branch_assignments().iter().enumerate()
                                {
                                    // The wall term is only used on its face, so the
                                    // branch's endpoint facts and identifications may be
                                    // assumed while checking it. Coordinates are shifted
                                    // to absolute dimension levels, matching `rec-or`.
                                    let mut assumed = crate::ext::Tope::top();
                                    for (coordinate, end) in assignment {
                                        let level = start + u32::from(*coordinate);
                                        if level > 200 {
                                            return Err(Failure::new(
                                                Kind::ResourceLimit,
                                                "EX.10",
                                                "wall face at an unsupported dimension level",
                                            ));
                                        }
                                        let node = crate::ext::FIRST_COORDINATE + level as u8;
                                        let atom = if *end {
                                            crate::ext::Tope::atom(crate::ext::TOP, node)
                                        } else {
                                            crate::ext::Tope::atom(node, crate::ext::BOTTOM)
                                        };
                                        assumed = assumed.and(&atom);
                                    }
                                    for (from, to) in &identifications[index] {
                                        let left = start + u32::from(*from);
                                        let right = start + u32::from(*to);
                                        if left > 200 || right > 200 {
                                            return Err(Failure::new(
                                                Kind::ResourceLimit,
                                                "EX.10",
                                                "wall identification at an unsupported dimension level",
                                            ));
                                        }
                                        let atom = crate::ext::Tope::atom(
                                            crate::ext::FIRST_COORDINATE + left as u8,
                                            crate::ext::FIRST_COORDINATE + right as u8,
                                        );
                                        let other = crate::ext::Tope::atom(
                                            crate::ext::FIRST_COORDINATE + right as u8,
                                            crate::ext::FIRST_COORDINATE + left as u8,
                                        );
                                        assumed = assumed.and(&atom).and(&other);
                                    }
                                    ctx.push_assumption(crate::value::Sort::Dim, assumed);
                                    let mut ty = family_value.clone();
                                    for (coordinate, end) in assignment {
                                        let level = start as usize + *coordinate as usize;
                                        ty = self.ev.restrict(&ty, level, *end, depth + 1)?;
                                    }
                                    for (from, to) in &identifications[index] {
                                        let level = start as usize + *from as usize;
                                        let target = Dim::var(start as usize + *to as usize);
                                        ty =
                                            self.ev.restrict_dim(&ty, level, &target, depth + 1)?;
                                    }
                                    let checked = self.check(ctx, wall.b, &ty, depth + 1);
                                    ctx.pop_assumption();
                                    checked?;
                                }
                                cursor = wall.c;
                            }
                            _ => {
                                return Err(Failure::new(
                                    Kind::IllTyped,
                                    "KN.2",
                                    "malformed wall list",
                                ));
                            }
                        }
                    }
                    Ok(level)
                })();
                for _ in 0..arity {
                    ctx.pop();
                }
                let level = result?;
                let value = crate::ext::eval_ext_type(self.ev, id, &outer, depth + 1)?;
                Ok((Rc::new(Val::Univ(level)), value))
            }
            crate::arena::Tag::ExtLam => Err(Failure::new(
                Kind::IllTyped,
                "EX.4",
                "extension abstraction needs an expected type",
            )),
            crate::arena::Tag::RecOr => {
                self.check_rec_or(ctx, node.a, node.b, node.c, node.d, None, depth + 1)
            }
            crate::arena::Tag::SRecOr => {
                self.check_srec_or(ctx, node.a, node.b, node.c, node.d, None, depth + 1)
            }
            crate::arena::Tag::TExt => self.synth_text_type(ctx, node, depth + 1),
            crate::arena::Tag::TExtApp => self.synth_text_app(ctx, node, depth + 1),
            crate::arena::Tag::TExtLam => Err(Failure::new(
                Kind::IllTyped,
                "EX.11",
                "shape abstraction needs an expected shape type",
            )),
            crate::arena::Tag::TermsNil | crate::arena::Tag::TermsCons => Err(Failure::new(
                Kind::IllTyped,
                "EX.11",
                "a shape argument list is not a term",
            )),
            crate::arena::Tag::ExtApp => {
                let (ext_ty, ext_value) = self.synth(ctx, node.a, depth + 1)?;
                match &*ext_ty {
                    Val::Ext { arity, family, .. } => {
                        let dims = crate::ext::eval_dims(self.ev, node.b, &ctx.env(), depth + 1)?;
                        if dims.len() != usize::from(*arity) {
                            return Err(Failure::new(
                                Kind::IllTyped,
                                "EX.5",
                                "extension application arity mismatch",
                            ));
                        }
                        let mut env = family.env.clone();
                        for dim in &dims {
                            env = env_cons_dim(dim.clone(), &env);
                        }
                        let ty = self.ev.eval(family.body, &env, depth + 1)?;
                        let value =
                            self.ev
                                .apply_ext(&ext_value, Some(&ext_ty), dims, depth + 1)?;
                        let value = crate::value::annotate_neutral(value, ty.clone());
                        Ok((ty, value))
                    }
                    _ => Err(Failure::new(
                        Kind::IllTyped,
                        "EX.5",
                        "extension application of a non-extension",
                    )),
                }
            }
            crate::arena::Tag::D0
            | crate::arena::Tag::D1
            | crate::arena::Tag::DVar
            | crate::arena::Tag::DAnd
            | crate::arena::Tag::DOr
            | crate::arena::Tag::DNot
            | crate::arena::Tag::FaceTop
            | crate::arena::Tag::FaceBot
            | crate::arena::Tag::FaceEq
            | crate::arena::Tag::FaceAnd
            | crate::arena::Tag::FaceOr
            | crate::arena::Tag::FaceNot
            | crate::arena::Tag::WallsEmpty
            | crate::arena::Tag::Wall
            | crate::arena::Tag::TopeLe
            | crate::arena::Tag::TopeTop
            | crate::arena::Tag::TopeBot
            | crate::arena::Tag::TopeAnd
            | crate::arena::Tag::TopeOr
            | crate::arena::Tag::DimsNil
            | crate::arena::Tag::DimsCons => Err(Failure::new(
                Kind::IllTyped,
                "SC.0",
                "dimension, face or tope term used in term position",
            )),
        }
    }

    /// Check an extension abstraction against an extension type.
    ///
    /// The body is checked in the context of the shape's dimensions. For every
    /// wall and every DNF branch of the wall's tope, the body and the wall term
    /// are restricted by the endpoints the branch pins in and compared at the
    /// restricted family (the face condition, as for `comp`).
    /// Check a shape tope-disjunction elimination `(srec-or phi psi a b)`.
    ///
    /// Same rule as `rec-or`, over the shape sort: atoms are shape variables
    /// and the two endpoints, and the side condition is the shape context.
    #[allow(clippy::too_many_arguments)]
    fn check_srec_or(
        &mut self,
        ctx: &mut Ctx,
        phi_term: TermId,
        psi_term: TermId,
        left: TermId,
        right: TermId,
        expected: Option<Rc<Val>>,
        depth: u32,
    ) -> Result<(Rc<Val>, Rc<Val>), Failure> {
        let phi = crate::text::eval_tope_shape(self.ev, phi_term, &ctx.env(), depth + 1)?;
        let psi = crate::text::eval_tope_shape(self.ev, psi_term, &ctx.env(), depth + 1)?;
        let context = ctx.shape_assumption();
        match crate::recor::entails(&context, &phi.or(&psi)) {
            Some(true) => {}
            Some(false) => {
                return Err(Failure::new(
                    Kind::IllTyped,
                    "EX.10",
                    "srec-or needs a shape tope disjunction that holds in context",
                ));
            }
            None => {
                return Err(Failure::new(
                    Kind::ResourceLimit,
                    "EX.10",
                    "srec-or tope disjunction is too large to decide",
                ));
            }
        }
        let (ty, left_value, right_value) = match expected {
            Some(ty) => {
                self.check(ctx, left, &ty, depth + 1)?;
                self.check(ctx, right, &ty, depth + 1)?;
                let left_value = self.eval_in(ctx, left, depth + 1)?;
                let right_value = self.eval_in(ctx, right, depth + 1)?;
                (ty, left_value, right_value)
            }
            None => {
                let (ty, left_value) = self.synth(ctx, left, depth + 1)?;
                self.check(ctx, right, &ty, depth + 1)?;
                let right_value = self.eval_in(ctx, right, depth + 1)?;
                (ty, left_value, right_value)
            }
        };
        // Agreement on the meet is checked by substituting the branch's endpoint
        // facts and identifications into both terms: matching the paper's
        // judgement under the tope context `phi and psi`.
        let both = phi.and(&psi);
        let identifications = both.branch_identifications();
        for (index, assignment) in both.branch_assignments().iter().enumerate() {
            let mut left_term = left;
            let mut right_term = right;
            let levels = ctx.ord_levels();
            for (level, end) in assignment {
                let Some(position) = levels.checked_sub(1 + u32::from(*level)) else {
                    continue;
                };
                let replacement = if *end {
                    self.ev.arena.two1()
                } else {
                    self.ev.arena.two0()
                };
                left_term = self
                    .ev
                    .arena
                    .subst_at(left_term, position, replacement, 0)?;
                right_term = self
                    .ev
                    .arena
                    .subst_at(right_term, position, replacement, 0)?;
            }
            for (from, to) in &identifications[index] {
                let Some(position) = levels.checked_sub(1 + u32::from(*from)) else {
                    continue;
                };
                let Some(target) = levels.checked_sub(1 + u32::from(*to)) else {
                    continue;
                };
                let replacement = self.ev.arena.var(target);
                left_term = self
                    .ev
                    .arena
                    .subst_at(left_term, position, replacement, 0)?;
                right_term = self
                    .ev
                    .arena
                    .subst_at(right_term, position, replacement, 0)?;
            }
            let left_here = self.eval_in(ctx, left_term, depth + 1)?;
            let right_here = self.eval_in(ctx, right_term, depth + 1)?;
            if !self
                .ev
                .conv(ctx.levels(), &ty, &left_here, &right_here, depth + 1)?
            {
                return Err(Failure::new(
                    Kind::IllTyped,
                    "EX.10",
                    "srec-or branches disagree where both topes hold",
                ));
            }
        }
        let value =
            crate::recor::value(crate::value::Sort::Shape, phi, psi, left_value, right_value);
        Ok((ty, value))
    }

    /// Check a tope-disjunction elimination `(rec-or phi psi a b)`.
    ///
    /// Both branches share a type; they must agree wherever both topes hold.
    /// The rule is the type elimination for tope disjunction of
    /// Riehl–Shulman (Figure ``tope-or``).
    #[allow(clippy::too_many_arguments)]
    fn check_rec_or(
        &mut self,
        ctx: &mut Ctx,
        phi_term: TermId,
        psi_term: TermId,
        left: TermId,
        right: TermId,
        expected: Option<Rc<Val>>,
        depth: u32,
    ) -> Result<(Rc<Val>, Rc<Val>), Failure> {
        let dims = ctx.dim_levels();
        if dims > 200 {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "EX.10",
                "rec-or under more than 200 bound dimensions",
            ));
        }
        let arity = dims as u8;
        let phi = crate::ext::eval_tope(self.ev, phi_term, &ctx.env(), 0, arity, depth + 1)?;
        let psi = crate::ext::eval_tope(self.ev, psi_term, &ctx.env(), 0, arity, depth + 1)?;
        // The branches form a total function only where the tope disjunction
        // holds. In a tope context (the face of an extension wall) the
        // disjunction may be assumed; outside one it must hold everywhere.
        let context = ctx.assumption_tope();
        match crate::recor::entails(&context, &phi.or(&psi)) {
            Some(true) => {}
            Some(false) => {
                return Err(Failure::new(
                    Kind::IllTyped,
                    "EX.10",
                    "rec-or needs a tope disjunction that holds everywhere",
                ));
            }
            None => {
                return Err(Failure::new(
                    Kind::ResourceLimit,
                    "EX.10",
                    "rec-or tope disjunction is too large to decide",
                ));
            }
        }
        let (ty, left_value, right_value) = match expected {
            Some(ty) => {
                self.check(ctx, left, &ty, depth + 1)?;
                self.check(ctx, right, &ty, depth + 1)?;
                let left_value = self.eval_in(ctx, left, depth + 1)?;
                let right_value = self.eval_in(ctx, right, depth + 1)?;
                (ty, left_value, right_value)
            }
            None => {
                let (ty, left_value) = self.synth(ctx, left, depth + 1)?;
                self.check(ctx, right, &ty, depth + 1)?;
                let right_value = self.eval_in(ctx, right, depth + 1)?;
                (ty, left_value, right_value)
            }
        };
        let both = phi.and(&psi);
        let matched = crate::ext::conv_under_tope(
            self.ev,
            ctx.levels(),
            0,
            &both,
            &ty,
            &left_value,
            &right_value,
            depth + 1,
        )?;
        if !matched {
            return Err(Failure::new(
                Kind::IllTyped,
                "EX.10",
                "rec-or branches disagree where both topes hold",
            ));
        }
        let value = crate::recor::value(crate::value::Sort::Dim, phi, psi, left_value, right_value);
        Ok((ty, value))
    }

    #[allow(clippy::too_many_arguments)]
    /// `TExt(n, φ, A, walls)`: an extension type over the interval type `Two`.
    fn synth_text_type(
        &mut self,
        ctx: &mut Ctx,
        node: crate::arena::Node,
        depth: u32,
    ) -> Result<(Rc<Val>, Rc<Val>), Failure> {
        let arity = node.a;
        if arity > crate::text::MAX_ARITY {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "EX.11",
                "shape arity above three",
            ));
        }
        let start = ctx.ord_levels();
        for _ in 0..arity {
            ctx.push_ty(Rc::new(Val::Two));
        }
        let result = (|| -> Result<u32, Failure> {
            let phi = crate::text::eval_tope_shape(self.ev, node.b, &ctx.env(), depth + 1)?;
            if !crate::text::tope_in_scope(&phi, start, arity as u8) {
                return Err(Failure::new(
                    Kind::IllScoped,
                    "SC.0",
                    "shape tope atom outside the shape variables",
                ));
            }
            let (level, _) = self.check_type(ctx, node.c, depth + 1)?;
            let family_at = self.eval_in(ctx, node.c, depth + 1)?;
            let mut cursor = node.d;
            loop {
                let wall = self.ev.arena.node(cursor);
                match wall.tag {
                    crate::arena::Tag::WallsEmpty => break,
                    crate::arena::Tag::Wall => {
                        let face =
                            crate::text::eval_tope_shape(self.ev, wall.a, &ctx.env(), depth + 1)?;
                        if !crate::text::tope_in_scope(&face, start, arity as u8) {
                            return Err(Failure::new(
                                Kind::IllScoped,
                                "SC.0",
                                "shape tope atom outside the shape variables",
                            ));
                        }
                        if !face.implies(&phi) {
                            return Err(Failure::new(
                                Kind::IllTyped,
                                "EX.11",
                                "shape wall lies outside the shape",
                            ));
                        }
                        // The wall term must inhabit the family wherever its face
                        // holds; checking it against the family at the shape
                        // variables is the stronger, sound condition.
                        self.check(ctx, wall.b, &family_at, depth + 1)?;
                        cursor = wall.c;
                    }
                    _ => {
                        return Err(Failure::new(Kind::IllTyped, "EX.11", "malformed wall list"));
                    }
                }
            }
            Ok(level)
        })();
        for _ in 0..arity {
            ctx.pop();
        }
        let level = result?;
        Ok((
            Rc::new(Val::Univ(level)),
            Rc::new(Val::TExt {
                arity: arity as u8,
                phi: Closure {
                    env: ctx.env(),
                    body: node.b,
                },
                family: Closure {
                    env: ctx.env(),
                    body: node.c,
                },
                walls: crate::text::eval_walls(self.ev, node.d, &ctx.env(), depth + 1)?,
            }),
        ))
    }

    /// `(text-app h u...)` applied to elements of `Two`.
    fn synth_text_app(
        &mut self,
        ctx: &mut Ctx,
        node: crate::arena::Node,
        depth: u32,
    ) -> Result<(Rc<Val>, Rc<Val>), Failure> {
        let (ty, value) = self.synth(ctx, node.a, depth + 1)?;
        let Val::TExt { arity, family, .. } = &*ty else {
            return Err(Failure::new(
                Kind::IllTyped,
                "EX.11",
                "shape application of a non-shape element",
            ));
        };
        let arity = *arity;
        let (args, arg_values) = self.synth_text_args(ctx, node.b, depth + 1)?;
        if usize::from(arity) != args.len() {
            return Err(Failure::new(
                Kind::IllTyped,
                "EX.11",
                "shape application arity mismatch",
            ));
        }
        let _ = args;
        let ty = crate::text::eval_at(self.ev, family, &arg_values, depth + 1)?;
        let value = crate::text::apply_text(self.ev, &value, arg_values, depth + 1)?;
        Ok((ty, value))
    }

    /// A shape argument list, each element checked against `Two`.
    fn synth_text_args(
        &mut self,
        ctx: &mut Ctx,
        list: TermId,
        depth: u32,
    ) -> Result<(Vec<TermId>, Vec<Rc<Val>>), Failure> {
        let mut terms = Vec::new();
        let mut values = Vec::new();
        let mut cursor = list;
        loop {
            let node = self.ev.arena.node(cursor);
            match node.tag {
                crate::arena::Tag::TermsNil => return Ok((terms, values)),
                crate::arena::Tag::TermsCons => {
                    let (arg_ty, arg_value) = self.synth(ctx, node.a, depth + 1)?;
                    if !matches!(&*arg_ty, Val::Two) {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "EX.11",
                            "a shape argument must be an element of Two",
                        ));
                    }
                    terms.push(node.a);
                    values.push(arg_value);
                    cursor = node.b;
                }
                _ => {
                    return Err(Failure::new(
                        Kind::IllTyped,
                        "EX.11",
                        "malformed shape argument list",
                    ));
                }
            }
        }
    }

    /// Check a shape abstraction against its expected shape type.
    #[allow(clippy::too_many_arguments)]
    fn check_text_lam(
        &mut self,
        ctx: &mut Ctx,
        node: crate::arena::Node,
        arity: u8,
        shape: &crate::ext::Tope,
        family: &Closure,
        walls: &[WallVal],
        depth: u32,
    ) -> Result<(), Failure> {
        if node.a as u8 != arity {
            return Err(Failure::new(
                Kind::IllTyped,
                "EX.11",
                "shape abstraction has the wrong arity",
            ));
        }
        let start = ctx.ord_levels();
        for _ in 0..u32::from(arity) {
            ctx.push_ty(Rc::new(Val::Two));
        }
        let result = (|| -> Result<(), Failure> {
            let vars = crate::text::shape_vars(start, arity);
            let family_at = crate::text::eval_at(self.ev, family, &vars, depth + 1)?;
            // The body is only required on the shape, so the shape's tope may be
            // assumed while checking it (Riehl-Shulman's shape context).
            let shifted = crate::text::shift_tope(shape, start);
            ctx.push_assumption(crate::value::Sort::Shape, shifted);
            let body_result = self.check(ctx, node.b, &family_at, depth + 1);
            ctx.pop_assumption();
            body_result?;
            for wall in walls {
                let env = crate::text::push_shape(&wall.face.env, &vars);
                let face = crate::text::eval_tope_shape(self.ev, wall.face.body, &env, depth + 1)?;
                let identifications = face.branch_identifications();
                for (index, assignment) in face.branch_assignments().iter().enumerate() {
                    let mut args = vars.clone();
                    let mut assumption = crate::ext::Tope::top();
                    for (node_coordinate, end) in assignment {
                        // Shape topes are stored over absolute ordinal levels;
                        // the binder index is the level minus the shape's base.
                        let level = u32::from(*node_coordinate);
                        if level < start || level - start >= u32::from(arity) {
                            return Err(Failure::new(
                                Kind::IllTyped,
                                "EX.11",
                                "shape branch assigns a variable outside the shape",
                            ));
                        }
                        args[(level - start) as usize] = if *end {
                            Rc::new(Val::Two1)
                        } else {
                            Rc::new(Val::Two0)
                        };
                        let node_id = crate::ext::FIRST_COORDINATE + level as u8;
                        let atom = if *end {
                            crate::ext::Tope::atom(crate::ext::TOP, node_id)
                        } else {
                            crate::ext::Tope::atom(node_id, crate::ext::BOTTOM)
                        };
                        assumption = assumption.and(&atom);
                    }
                    for (from, to) in &identifications[index] {
                        let from_level = u32::from(*from);
                        let to_level = u32::from(*to);
                        if from_level < start
                            || to_level < start
                            || from_level - start >= u32::from(arity)
                            || to_level - start >= u32::from(arity)
                        {
                            continue;
                        }
                        args[(from_level - start) as usize] =
                            args[(to_level - start) as usize].clone();
                        let left = crate::ext::FIRST_COORDINATE + from_level as u8;
                        let right = crate::ext::FIRST_COORDINATE + to_level as u8;
                        assumption = assumption
                            .and(&crate::ext::Tope::atom(left, right))
                            .and(&crate::ext::Tope::atom(right, left));
                    }
                    let family_arg = crate::text::eval_at(self.ev, family, &args, depth + 1)?;
                    let body_arg = self.ev.eval(
                        node.b,
                        &ctx.env_with_shape(start, arity, &args),
                        depth + 1,
                    )?;
                    let wall_arg = crate::text::eval_at(self.ev, &wall.term, &args, depth + 1)?;
                    let matched = crate::text::conv_under_assumption(
                        self.ev,
                        ctx.levels(),
                        &family_arg,
                        &body_arg,
                        &wall_arg,
                        &assumption,
                        depth + 1,
                    )?;
                    if !matched {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "EX.11",
                            "shape abstraction does not match its wall",
                        ));
                    }
                }
            }
            Ok(())
        })();
        for _ in 0..u32::from(arity) {
            ctx.pop();
        }
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn check_ext_lam(
        &mut self,
        ctx: &mut Ctx,
        arity: u8,
        body: TermId,
        family: &Closure,
        walls: &[WallVal],
        rule: &'static str,
        depth: u32,
    ) -> Result<(), Failure> {
        let start = ctx.dim_levels();
        for _ in 0..u32::from(arity) {
            ctx.push_dim(Regime::Directed)?;
        }
        let result = (|| -> Result<(), Failure> {
            let family_value =
                crate::ext::eval_ext_closure(self.ev, family, start, arity, depth + 1)?;
            self.check(ctx, body, &family_value, depth + 1)?;
            let body_value = self.ev.eval(body, &ctx.env(), depth + 1)?;
            for wall in walls {
                let face = crate::ext::eval_tope(
                    self.ev,
                    wall.face.body,
                    &ctx.env(),
                    start,
                    arity,
                    depth + 1,
                )?;
                let term_value =
                    crate::ext::eval_ext_closure(self.ev, &wall.term, start, arity, depth + 1)?;
                let matched = crate::ext::conv_under_tope(
                    self.ev,
                    ctx.levels(),
                    start,
                    &face,
                    &family_value,
                    &body_value,
                    &term_value,
                    depth + 1,
                )?;
                if !matched {
                    return Err(Failure::new(
                        Kind::IllTyped,
                        rule,
                        "extension boundary does not match",
                    ));
                }
            }
            Ok(())
        })();
        for _ in 0..u32::from(arity) {
            ctx.pop();
        }
        result
    }

    pub(crate) fn check(
        &mut self,
        ctx: &mut Ctx,
        id: TermId,
        expected: &Rc<Val>,
        depth: u32,
    ) -> Result<(), Failure> {
        check_depth(depth)?;
        self.ev.budget.spend(1)?;
        let node = self.ev.arena.node(id);
        match node.tag {
            // GL.3: a system split is a partial element on each side. The left
            // branch only has to inhabit the expected type where the face
            // holds, the right branch only where it fails; each branch of the
            // face restricts the expected type by its endpoint assignment.
            crate::arena::Tag::FSplit => {
                let face = self.eval_face_in(ctx, node.c, depth + 1)?;
                if face.has_order() {
                    return Err(Failure::new(
                        Kind::Inconclusive,
                        "KN.3",
                        "system split over an order atom",
                    ));
                }
                let negated = self.ev.arena.face_not(node.c);
                let complement = self.eval_face_in(ctx, negated, depth + 1)?;
                for (branches, term) in [(face, node.a), (complement, node.b)] {
                    for assignment in branches.branch_assignments() {
                        let mut ty = expected.clone();
                        for (level, end) in assignment {
                            ty = self.ev.restrict(&ty, level, end, depth + 1)?;
                        }
                        self.check(ctx, term, &ty, depth + 1)?;
                    }
                }
                Ok(())
            }
            crate::arena::Tag::Lam => match &**expected {
                Val::Pi(domain, codomain) => {
                    ctx.push_ty(domain.clone());
                    let level = ctx.ord_levels() - 1;
                    let variable = crate::value::neutral_typed(level, domain.clone());
                    let body_expected = self.ev.eval_closure(codomain, variable, depth + 1)?;
                    let result = self.check(ctx, node.a, &body_expected, depth + 1);
                    ctx.pop();
                    result
                }
                _ => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.5",
                    "lambda checked against a non-function type",
                )),
            },
            crate::arena::Tag::PathLam => match &**expected {
                Val::Path(family, left, right) => {
                    let outer = ctx.env();
                    ctx.push_dim(Regime::Cubical)?;
                    let dim_level = ctx.dim_levels() - 1;
                    let body_expected = self.ev.eval_closure_dim(
                        family,
                        Dim::var(dim_level as usize),
                        depth + 1,
                    )?;
                    let body = self.check(ctx, node.a, &body_expected, depth + 1);
                    ctx.pop();
                    body?;
                    let levels = ctx.levels();
                    let at_zero = env_cons_dim(Dim::zero(), &outer);
                    let value_zero = self.ev.eval(node.a, &at_zero, depth + 1)?;
                    let type_zero = self.ev.eval_closure_dim(family, Dim::zero(), depth + 1)?;
                    if !self
                        .ev
                        .conv(levels, &type_zero, &value_zero, left, depth + 1)?
                    {
                        let lv = self.ev.quote(levels, left, depth + 1)?;
                        let av = self.ev.quote(levels, &value_zero, depth + 1)?;
                        let ls = crate::print::pretty(self.ev.arena, lv);
                        let as_ = crate::print::pretty(self.ev.arena, av);
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "TY.17",
                            format!("left: expected {ls} actual {as_}"),
                        ));
                    }
                    let at_one = env_cons_dim(Dim::one(), &outer);
                    let value_one = self.ev.eval(node.a, &at_one, depth + 1)?;
                    let type_one = self.ev.eval_closure_dim(family, Dim::one(), depth + 1)?;
                    if !self
                        .ev
                        .conv(levels, &type_one, &value_one, right, depth + 1)?
                    {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "TY.17",
                            "path right endpoint does not match",
                        ));
                    }
                    Ok(())
                }
                other => {
                    let q = self.ev.quote(ctx.levels(), expected, depth + 1)?;
                    let qs = crate::print::pretty(self.ev.arena, q);
                    let _ = other;
                    Err(Failure::new(
                        Kind::IllTyped,
                        "TY.5",
                        format!(
                            "path abstraction checked against a non-path type: {qs} for {t}",
                            t = crate::print::pretty(self.ev.arena, id)
                        ),
                    ))
                }
            },
            crate::arena::Tag::GlueElem => match &**expected {
                Val::Glue {
                    face,
                    ty,
                    base,
                    fwd,
                    ..
                } => {
                    let element_face = self.eval_face_in(ctx, node.a, depth + 1)?;
                    if element_face != *face {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "TY.20",
                            "glue element face does not match the glue type",
                        ));
                    }
                    self.check(ctx, node.b, ty, depth + 1)?;
                    self.check(ctx, node.c, base, depth + 1)?;
                    let partial = self.eval_in(ctx, node.b, depth + 1)?;
                    let total = self.eval_in(ctx, node.c, depth + 1)?;
                    let image = self.ev.apply(fwd, partial, depth + 1)?;
                    let levels = ctx.levels();
                    if !self
                        .ev
                        .conv_under_face(levels, face, base, &image, &total, depth + 1)?
                    {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "TY.20",
                            "glue side condition fails on the face",
                        ));
                    }
                    Ok(())
                }
                _ => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.20",
                    "glue element checked against a non-glue type",
                )),
            },
            crate::arena::Tag::RecOr => {
                let (_, value) = self.check_rec_or(
                    ctx,
                    node.a,
                    node.b,
                    node.c,
                    node.d,
                    Some(expected.clone()),
                    depth + 1,
                )?;
                let _ = value;
                Ok(())
            }
            crate::arena::Tag::SRecOr => {
                let (_, value) = self.check_srec_or(
                    ctx,
                    node.a,
                    node.b,
                    node.c,
                    node.d,
                    Some(expected.clone()),
                    depth + 1,
                )?;
                let _ = value;
                Ok(())
            }
            crate::arena::Tag::TExtLam => match &**expected {
                Val::TExt {
                    arity,
                    phi,
                    family,
                    walls,
                } => {
                    let vars = crate::text::shape_vars(ctx.ord_levels(), *arity);
                    let env = crate::text::push_shape(&phi.env, &vars);
                    let assumption =
                        crate::text::eval_tope_shape(self.ev, phi.body, &env, depth + 1)?;
                    self.check_text_lam(ctx, node, *arity, &assumption, family, walls, depth)
                }
                _ => Err(Failure::new(
                    Kind::IllTyped,
                    "EX.11",
                    "shape abstraction checked against a non-shape type",
                )),
            },
            crate::arena::Tag::ExtLam => match &**expected {
                Val::Ext {
                    arity,
                    family,
                    walls,
                    ..
                } => {
                    if node.a as u8 != *arity {
                        return Err(Failure::new(
                            Kind::IllTyped,
                            "EX.4",
                            "extension abstraction has the wrong arity",
                        ));
                    }
                    self.check_ext_lam(ctx, *arity, node.b, family, walls, "EX.4", depth)
                }
                _ => Err(Failure::new(
                    Kind::IllTyped,
                    "EX.4",
                    "extension abstraction checked against a non-extension type",
                )),
            },
            // `hom-lam` is the one-dimensional case. It keeps its own rule
            // identifier so that the directed regressions stay stable.
            crate::arena::Tag::HomLam => match &**expected {
                Val::Ext {
                    arity: 1,
                    family,
                    walls,
                    ..
                } => self.check_ext_lam(ctx, 1, node.a, family, walls, "TY.24", depth),
                _ => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.24",
                    "hom abstraction checked against a non-hom type",
                )),
            },
            crate::arena::Tag::Pair => match &**expected {
                Val::Sigma(first, second) => {
                    self.check(ctx, node.a, first, depth + 1)?;
                    let first_value = self.eval_in(ctx, node.a, depth + 1)?;
                    let second_ty = self.ev.eval_closure(second, first_value, depth + 1)?;
                    self.check(ctx, node.b, &second_ty, depth + 1)
                }
                _ => Err(Failure::new(
                    Kind::IllTyped,
                    "TY.8",
                    "pair checked against a non-sigma type",
                )),
            },
            crate::arena::Tag::Ann => {
                let (_, annotated) = self.check_type(ctx, node.b, depth + 1)?;
                let levels = ctx.levels();
                if !self.ev.conv_type(levels, &annotated, expected, depth + 1)? {
                    return Err(Failure::new(
                        Kind::IllTyped,
                        "TY.15",
                        "annotation does not match the expected type",
                    ));
                }
                self.check(ctx, node.a, expected, depth + 1)
            }
            _ => {
                let (actual, _) = self.synth(ctx, id, depth + 1)?;
                let levels = ctx.levels();
                if self.ev.conv_type(levels, &actual, expected, depth + 1)? {
                    Ok(())
                } else {
                    let actual_term = self.ev.quote(levels, &actual, depth + 1)?;
                    let expected_term = self.ev.quote(levels, expected, depth + 1)?;
                    // Equal normal forms are equal types: every value is
                    // definitionally its read-back, and terms are interned, so
                    // equal handles are one normal form (CV.17). This catches
                    // what the structural comparison misses on glue types.
                    if actual_term == expected_term {
                        return Ok(());
                    }
                    Err(Failure::new(
                        Kind::IllTyped,
                        "CV.2",
                        format!(
                            "type mismatch: {t} : {a} expected {b}",
                            t = crate::print::pretty(self.ev.arena, id),
                            a = crate::print::pretty(self.ev.arena, actual_term),
                            b = crate::print::pretty(self.ev.arena, expected_term)
                        ),
                    ))
                }
            }
        }
    }
}
