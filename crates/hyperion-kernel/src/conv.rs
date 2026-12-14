//! Type-directed conversion on semantic values.

use std::rc::Rc;

use crate::arena::TermId;
use crate::core::{Failure, check_depth};
use crate::face::Dim;
use crate::value::{Closure, Evaluator, Head, Levels, Neutral, Spine, Val, neutral};

impl<'a> Evaluator<'a> {
    /// Compare two values at a type.
    pub(crate) fn conv(
        &mut self,
        levels: Levels,
        ty: &Rc<Val>,
        a: &Rc<Val>,
        b: &Rc<Val>,
        depth: u32,
    ) -> Result<bool, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        if Rc::ptr_eq(a, b) {
            return Ok(true);
        }
        if self.conv_split(levels, Some(ty), a, b, depth + 1)? {
            return Ok(true);
        }
        // A glue element on a decided face is its partial or base component,
        // whichever side of the face is active.
        if !matches!(&**ty, Val::Glue { .. }) {
            if let Val::GlueElem { face, term, base } = &**a {
                if face.is_bottom() {
                    return self.conv(levels, ty, base, b, depth + 1);
                }
                if face.is_top() {
                    return self.conv(levels, ty, term, b, depth + 1);
                }
            }
            if let Val::GlueElem { face, term, base } = &**b {
                if face.is_bottom() {
                    return self.conv(levels, ty, a, base, depth + 1);
                }
                if face.is_top() {
                    return self.conv(levels, ty, a, term, depth + 1);
                }
            }
        }
        // Tope-disjunction elimination: a decided branch is that branch.
        if !matches!(&**ty, Val::RecOr { .. }) {
            if let Val::RecOr {
                sort: _,
                phi,
                psi,
                left,
                right,
            } = &**a
            {
                if phi.is_top() {
                    return self.conv(levels, ty, left, b, depth + 1);
                }
                if psi.is_top() {
                    return self.conv(levels, ty, right, b, depth + 1);
                }
            }
            if let Val::RecOr {
                sort: _,
                phi,
                psi,
                left,
                right,
            } = &**b
            {
                if phi.is_top() {
                    return self.conv(levels, ty, a, left, depth + 1);
                }
                if psi.is_top() {
                    return self.conv(levels, ty, a, right, depth + 1);
                }
            }
        }
        if let (
            Val::RecOr {
                sort: s1,
                phi: p1,
                psi: q1,
                left: l1,
                right: r1,
            },
            Val::RecOr {
                sort: s2,
                phi: p2,
                psi: q2,
                left: l2,
                right: r2,
            },
        ) = (&**a, &**b)
        {
            if s1 != s2 || p1 != p2 || q1 != q2 {
                return Ok(false);
            }
            return Ok(self.conv(levels, ty, l1, l2, depth + 1)?
                && self.conv(levels, ty, r1, r2, depth + 1)?);
        }
        match &**ty {
            Val::Pi(domain, codomain) => {
                let fresh = crate::value::neutral_typed(levels.ord, domain.clone());
                let ca = self.apply(a, fresh.clone(), depth + 1)?;
                let cb = self.apply(b, fresh.clone(), depth + 1)?;
                let codomain = self.eval_closure(codomain, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                self.conv(inner, &codomain, &ca, &cb, depth + 1)
            }
            Val::Sigma(first, second) => {
                let fa = self.do_fst(a, depth + 1)?;
                let fb = self.do_fst(b, depth + 1)?;
                if !self.conv(levels, first, &fa, &fb, depth + 1)? {
                    return Ok(false);
                }
                let second = self.eval_closure(second, fa, depth + 1)?;
                let sa = self.do_snd(a, depth + 1)?;
                let sb = self.do_snd(b, depth + 1)?;
                self.conv(levels, &second, &sa, &sb, depth + 1)
            }
            Val::Univ(_) => self.conv_type(levels, a, b, depth + 1),
            Val::Path(family, _, _) => {
                let dim = Dim::var(levels.dim as usize);
                let ta = self.apply_dim(a, dim.clone(), depth + 1)?;
                let tb = self.apply_dim(b, dim.clone(), depth + 1)?;
                let ty = self.eval_closure_dim(family, dim, depth + 1)?;
                let inner = Levels::new(levels.ord, levels.dim + 1);
                self.conv(inner, &ty, &ta, &tb, depth + 1)
            }
            Val::Glue { face, ty, base, .. } => {
                if face.is_top() || face.is_bottom() {
                    let top = face.is_top();
                    let unwrap = |value: &Rc<Val>| -> Rc<Val> {
                        if let Val::GlueElem { term, base, .. } = &**value {
                            if top { term.clone() } else { base.clone() }
                        } else {
                            value.clone()
                        }
                    };
                    let left = unwrap(a);
                    let right = unwrap(b);
                    let target = if top { ty } else { base };
                    return self.conv(levels, target, &left, &right, depth + 1);
                }
                Ok(match (&**a, &**b) {
                    (
                        Val::GlueElem {
                            face: f1,
                            term: t1,
                            base: b1,
                        },
                        Val::GlueElem {
                            face: f2,
                            term: t2,
                            base: b2,
                        },
                    ) => {
                        f1 == f2
                            && self.conv(levels, ty, t1, t2, depth + 1)?
                            && self.conv(levels, base, b1, b2, depth + 1)?
                    }
                    _ => self.compare_values(levels, a, b, depth + 1)?,
                })
            }
            Val::Two => match (&**a, &**b) {
                (Val::Two0, Val::Two0) | (Val::Two1, Val::Two1) => Ok(true),
                (Val::Vertex(x), Val::Vertex(y)) => Ok(x == y),
                (Val::Ne(x), Val::Ne(y)) => self.compare_neutral(levels, x, y, depth + 1),
                _ => self.compare_values(levels, a, b, depth + 1),
            },
            Val::Le(..) => Ok(true),
            Val::Ext { .. } => crate::ext::conv_ext(self, levels, ty, a, b, depth + 1),
            Val::TExt { .. } => crate::text::conv_text(self, levels, ty, a, b, depth + 1),
            Val::Hit { .. } => crate::hit::conv_value(self, levels, a, b, depth + 1),
            Val::Bool => match (&**a, &**b) {
                (Val::True, Val::True) | (Val::False, Val::False) => Ok(true),
                (Val::Ne(x), Val::Ne(y)) => self.compare_neutral(levels, x, y, depth + 1),
                _ => self.compare_values(levels, a, b, depth + 1),
            },
            Val::Nat => match (&**a, &**b) {
                (Val::Zero, Val::Zero) => Ok(true),
                (Val::Suc(x), Val::Suc(y)) => self.conv(levels, ty, x, y, depth + 1),
                (Val::Two, Val::Two) | (Val::Empty, Val::Empty) => Ok(true),
                (Val::Le(a1, b1), Val::Le(a2, b2)) => {
                    let two = Rc::new(Val::Two);
                    Ok(self.conv(levels, &two, a1, a2, depth + 1)?
                        && self.conv(levels, &two, b1, b2, depth + 1)?)
                }
                (Val::Ne(x), Val::Ne(y)) => self.compare_neutral(levels, x, y, depth + 1),
                _ => self.compare_values(levels, a, b, depth + 1),
            },
            _ => self.compare_values(levels, a, b, depth + 1),
        }
    }

    /// CV.19: conversion through a system split.
    ///
    /// `fsplit φ l r` is `l` where `φ` holds and `r` elsewhere, so it is equal
    /// to a value `v` as soon as *both* branches are — no face can then tell
    /// the two apart — and two splits over the same face are equal when their
    /// branches are. This is what makes `fsplit φ X X` the value `X`, which the
    /// two-sided `ua` needs where its glue face is total.
    ///
    /// The rule only ever adds equalities: a split that it does not decide
    /// falls through to the ordinary comparison, so no previously accepted or
    /// rejected judgement changes. `ty` is the type to compare at, or `None`
    /// for a comparison of types.
    fn conv_split(
        &mut self,
        levels: Levels,
        ty: Option<&Rc<Val>>,
        a: &Rc<Val>,
        b: &Rc<Val>,
        depth: u32,
    ) -> Result<bool, Failure> {
        check_depth(depth)?;
        if !matches!(&**a, Val::FSplit { .. }) && !matches!(&**b, Val::FSplit { .. }) {
            return Ok(false);
        }
        self.budget.spend(1)?;
        let at = |evaluator: &mut Self, x: &Rc<Val>, y: &Rc<Val>| match ty {
            Some(ty) => evaluator.conv(levels, ty, x, y, depth + 1),
            None => evaluator.conv_type(levels, x, y, depth + 1),
        };
        if let (
            Val::FSplit {
                face: left_face,
                left: l1,
                right: r1,
            },
            Val::FSplit {
                face: right_face,
                left: l2,
                right: r2,
            },
        ) = (&**a, &**b)
            && left_face == right_face
            && at(self, l1, l2)?
            && at(self, r1, r2)?
        {
            return Ok(true);
        }
        if let Val::FSplit { left, right, .. } = &**a
            && at(self, left, b)?
            && at(self, right, b)?
        {
            return Ok(true);
        }
        if let Val::FSplit { left, right, .. } = &**b
            && at(self, a, left)?
            && at(self, a, right)?
        {
            return Ok(true);
        }
        Ok(false)
    }

    /// Compare two type values.
    pub(crate) fn conv_type(
        &mut self,
        levels: Levels,
        a: &Rc<Val>,
        b: &Rc<Val>,
        depth: u32,
    ) -> Result<bool, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        if Rc::ptr_eq(a, b) {
            return Ok(true);
        }
        if self.conv_split(levels, None, a, b, depth + 1)? {
            return Ok(true);
        }
        if let Val::Glue { face, ty, base, .. } = &**a {
            if face.is_top() {
                return self.conv_type(levels, ty, b, depth + 1);
            }
            if face.is_bottom() {
                return self.conv_type(levels, base, b, depth + 1);
            }
        }
        if let Val::Glue { face, ty, base, .. } = &**b {
            if face.is_top() {
                return self.conv_type(levels, a, ty, depth + 1);
            }
            if face.is_bottom() {
                return self.conv_type(levels, a, base, depth + 1);
            }
        }
        match (&**a, &**b) {
            (Val::Univ(k1), Val::Univ(k2)) => Ok(k1 == k2),
            (Val::Pi(d1, c1), Val::Pi(d2, c2)) => {
                if !self.conv_type(levels, d1, d2, depth + 1)? {
                    return Ok(false);
                }
                let fresh = crate::value::neutral_typed(levels.ord, d1.clone());
                let b1 = self.eval_closure(c1, fresh.clone(), depth + 1)?;
                let b2 = self.eval_closure(c2, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                self.conv_type(inner, &b1, &b2, depth + 1)
            }
            (Val::Sigma(d1, c1), Val::Sigma(d2, c2)) => {
                if !self.conv_type(levels, d1, d2, depth + 1)? {
                    return Ok(false);
                }
                let fresh = crate::value::neutral_typed(levels.ord, d1.clone());
                let b1 = self.eval_closure(c1, fresh.clone(), depth + 1)?;
                let b2 = self.eval_closure(c2, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                self.conv_type(inner, &b1, &b2, depth + 1)
            }
            (Val::Path(f1, l1, r1), Val::Path(f2, l2, r2)) => {
                let dim = Dim::var(levels.dim as usize);
                let body1 = self.eval_closure_dim(f1, dim.clone(), depth + 1)?;
                let body2 = self.eval_closure_dim(f2, dim, depth + 1)?;
                let inner = Levels::new(levels.ord, levels.dim + 1);
                if !self.conv_type(inner, &body1, &body2, depth + 1)? {
                    return Ok(false);
                }
                let left_ty = self.eval_closure_dim(f1, Dim::zero(), depth + 1)?;
                if !self.conv(levels, &left_ty, l1, l2, depth + 1)? {
                    return Ok(false);
                }
                let right_ty = self.eval_closure_dim(f1, Dim::one(), depth + 1)?;
                self.conv(levels, &right_ty, r1, r2, depth + 1)
            }
            (
                Val::Glue {
                    face: f1,
                    ty: t1,
                    base: b1,
                    fwd: fw1,
                    inv: iv1,
                    ..
                },
                Val::Glue {
                    face: f2,
                    ty: t2,
                    base: b2,
                    fwd: fw2,
                    inv: iv2,
                    ..
                },
            ) => {
                if f1 != f2 {
                    return Ok(false);
                }
                if !self.conv_type(levels, t1, t2, depth + 1)? {
                    return Ok(false);
                }
                if !self.conv_type(levels, b1, b2, depth + 1)? {
                    return Ok(false);
                }
                let fresh = crate::value::neutral_typed(levels.ord, t1.clone());
                let left1 = self.apply(fw1, fresh.clone(), depth + 1)?;
                let left2 = self.apply(fw2, fresh, depth + 1)?;
                let inner = Levels::new(levels.ord + 1, levels.dim);
                if !self.conv(inner, b1, &left1, &left2, depth + 1)? {
                    return Ok(false);
                }
                match (iv1, iv2) {
                    (Some(iv1), Some(iv2)) => {
                        let fresh = crate::value::neutral_typed(levels.ord, b1.clone());
                        let right1 = self.apply(iv1, fresh.clone(), depth + 1)?;
                        let right2 = self.apply(iv2, fresh, depth + 1)?;
                        self.conv(inner, t1, &right1, &right2, depth + 1)
                    }
                    _ => Ok(true),
                }
            }
            (
                Val::Ext {
                    arity: n1,
                    family: f1,
                    ..
                },
                Val::Ext {
                    arity: n2,
                    family: f2,
                    ..
                },
            ) => crate::ext::conv_ext_type(self, levels, a, b, *n1, *n2, f1, f2, depth + 1),
            (
                Val::TExt {
                    arity: n1,
                    family: f1,
                    ..
                },
                Val::TExt {
                    arity: n2,
                    family: f2,
                    ..
                },
            ) => crate::text::conv_text_type(self, levels, *n1, *n2, f1, f2, a, b, depth + 1),
            (Val::Hit { .. }, Val::Hit { .. }) => {
                crate::hit::conv_type(self, levels, a, b, depth + 1)
            }
            (Val::Bool, Val::Bool) | (Val::Nat, Val::Nat) => Ok(true),
            (Val::Two, Val::Two) | (Val::Empty, Val::Empty) => Ok(true),
            (Val::Le(a1, b1), Val::Le(a2, b2)) => {
                let two = Rc::new(Val::Two);
                Ok(self.conv(levels, &two, a1, a2, depth + 1)?
                    && self.conv(levels, &two, b1, b2, depth + 1)?)
            }
            (Val::Ne(x), Val::Ne(y)) => self.compare_neutral(levels, x, y, depth + 1),
            _ => self.compare_values(levels, a, b, depth + 1),
        }
    }

    /// Conservative value comparison by canonical read-back.
    pub(crate) fn compare_values(
        &mut self,
        levels: Levels,
        a: &Rc<Val>,
        b: &Rc<Val>,
        depth: u32,
    ) -> Result<bool, Failure> {
        if Rc::ptr_eq(a, b) {
            return Ok(true);
        }
        if let (
            Val::Comp {
                family: f1,
                base: b1,
                walls: w1,
            },
            Val::Comp {
                family: f2,
                base: b2,
                walls: w2,
            },
        ) = (&**a, &**b)
        {
            // The structural comparison is conservative; a canonical read-back
            // of both composites may still coincide.
            if self.compare_comp(levels, f1, b1, w1, f2, b2, w2, depth + 1)? {
                return Ok(true);
            }
        }
        let ta = self.quote(levels, a, depth + 1)?;
        let tb = self.quote(levels, b, depth + 1)?;
        Ok(ta == tb)
    }

    #[allow(clippy::too_many_arguments)]
    fn compare_comp(
        &mut self,
        levels: Levels,
        f1: &Closure,
        b1: &Rc<Val>,
        w1: &[crate::value::WallVal],
        f2: &Closure,
        b2: &Rc<Val>,
        w2: &[crate::value::WallVal],
        depth: u32,
    ) -> Result<bool, Failure> {
        let dim = Dim::var(levels.dim as usize);
        let t1 = self.eval_closure_dim(f1, dim.clone(), depth + 1)?;
        let t2 = self.eval_closure_dim(f2, dim, depth + 1)?;
        let inner = Levels::new(levels.ord, levels.dim + 1);
        if !self.conv_type(inner, &t1, &t2, depth + 1)? {
            return Ok(false);
        }
        if !self.compare_values(levels, b1, b2, depth + 1)? {
            return Ok(false);
        }
        if w1.len() != w2.len() {
            return Ok(false);
        }
        for (x, y) in w1.iter().zip(w2) {
            let dim = Dim::var(levels.dim as usize);
            let face1 = self.eval_face_closure(&x.face, dim.clone(), depth + 1)?;
            let face2 = self.eval_face_closure(&y.face, dim.clone(), depth + 1)?;
            if face1 != face2 {
                return Ok(false);
            }
            let term1 = self.eval_closure_dim(&x.term, dim.clone(), depth + 1)?;
            let term2 = self.eval_closure_dim(&y.term, dim, depth + 1)?;
            if !self.compare_values(inner, &term1, &term2, depth + 1)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn compare_neutral(
        &mut self,
        levels: Levels,
        x: &Neutral,
        y: &Neutral,
        depth: u32,
    ) -> Result<bool, Failure> {
        match (&x.head, &y.head) {
            (Head::Var(i), Head::Var(j)) if i == j => {}
            (Head::Global(i), Head::Global(j)) if i == j => {}
            (Head::Stuck(a), Head::Stuck(b)) => {
                let (a, b) = (a.clone(), b.clone());
                if !self.compare_values(levels, &a, &b, depth + 1)? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
        if x.spine.len() != y.spine.len() {
            return Ok(false);
        }
        for (left, right) in x.spine.iter().zip(&y.spine) {
            let same = match (left, right) {
                (Spine::App { value: a, ty: ta }, Spine::App { value: b, ty: tb }) => {
                    match (ta, tb) {
                        (Some(ta), Some(_)) => self.conv(levels, ta, a, b, depth + 1)?,
                        _ => self.compare_values(levels, a, b, depth + 1)?,
                    }
                }
                (Spine::Fst, Spine::Fst) | (Spine::Snd, Spine::Snd) => true,
                (Spine::PathApp { dim: a, .. }, Spine::PathApp { dim: b, .. }) => a == b,
                (Spine::ExtApp { dims: a, .. }, Spine::ExtApp { dims: b, .. }) => a == b,
                (
                    Spine::TwoElim {
                        motive: m1,
                        case0: a1,
                        case1: b1,
                    },
                    Spine::TwoElim {
                        motive: m2,
                        case0: a2,
                        case1: b2,
                    },
                ) => {
                    self.compare_closures(levels, m1, m2, depth + 1)?
                        && self.compare_values(levels, a1, a2, depth + 1)?
                        && self.compare_values(levels, b1, b2, depth + 1)?
                }

                (
                    Spine::BoolElim {
                        motive: m1,
                        yes: y1,
                        no: n1,
                    },
                    Spine::BoolElim {
                        motive: m2,
                        yes: y2,
                        no: n2,
                    },
                ) => {
                    self.compare_closures(levels, m1, m2, depth + 1)?
                        && self.compare_values(levels, y1, y2, depth + 1)?
                        && self.compare_values(levels, n1, n2, depth + 1)?
                }
                (
                    Spine::NatElim {
                        motive: m1,
                        zero: z1,
                        step: s1,
                    },
                    Spine::NatElim {
                        motive: m2,
                        zero: z2,
                        step: s2,
                    },
                ) => {
                    self.compare_closures(levels, m1, m2, depth + 1)?
                        && self.compare_values(levels, z1, z2, depth + 1)?
                        && self.compare_values(levels, s1, s2, depth + 1)?
                }
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn compare_closures(
        &mut self,
        levels: Levels,
        a: &Closure,
        b: &Closure,
        depth: u32,
    ) -> Result<bool, Failure> {
        let fresh = neutral(levels.ord);
        let va = self.eval_closure(a, fresh.clone(), depth + 1)?;
        let vb = self.eval_closure(b, fresh, depth + 1)?;
        let inner = Levels::new(levels.ord + 1, levels.dim);
        self.conv_type(inner, &va, &vb, depth + 1)
    }

    /// Normalise a value at the given levels and return its canonical term.
    #[allow(dead_code)]
    pub(crate) fn normalize(&mut self, levels: Levels, value: &Rc<Val>) -> Result<TermId, Failure> {
        self.quote(levels, value, 0)
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::arena::Arena;
    use crate::core::{Budget, Limits};
    use crate::value::{env_cons_ord, neutral};

    #[test]
    fn typed_spines_compare_eta_arguments() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let function_type = Rc::new(Val::Pi(
            Rc::new(Val::Bool),
            Closure {
                env: None,
                body: bool_ty,
            },
        ));
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);

        let function = neutral(0);
        let argument = neutral(1);
        let env = env_cons_ord(argument.clone(), &None);
        let var0 = evaluator.arena.var(0);
        let var1 = evaluator.arena.var(1);
        let body = evaluator.arena.app(var1, var0);
        let eta_argument = Rc::new(Val::Lam(Closure { env, body }));

        let applied = evaluator
            .apply_typed(&function, argument, function_type.clone(), 0)
            .expect("apply");
        let applied_eta = evaluator
            .apply_typed(&function, eta_argument, function_type, 0)
            .expect("apply eta");
        let result_type = Rc::new(Val::Bool);
        let levels = Levels::new(2, 0);
        assert!(
            evaluator
                .conv(levels, &result_type, &applied, &applied_eta, 0)
                .expect("conv")
        );
    }
}
