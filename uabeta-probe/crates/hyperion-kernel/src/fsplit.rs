//! Face-disjunction elimination and multi-wall composition in the universe.
//!
//! CCHM writes a `Glue` type over a *system* `[φ₁ ↦ (T₁,f₁), …, φₙ ↦ (Tₙ,fₙ)]`.
//! Our `Glue` node carries one face and one total type, which is enough for a
//! single side but not for the universe composition rule of §7.1 when the
//! composite has several walls. Rather than widen `Glue` — and with it the
//! five-step composition of the appendix, `unglue` and conversion — we keep
//! `Glue` single-faced and give its type and equivalence fields a *system
//! split*: `fsplit φ a b` is `a` where `φ` holds and `b` elsewhere (GL.3).
//!
//! A system over `φ₁ … φₙ` then folds to the single face `φ₁ ∨ … ∨ φₙ` with
//! `fsplit φ₁ X₁ (fsplit φ₂ X₂ (… Xₙ))` in the type and equivalence slots.
//! Everything downstream is generic in the face formula, so it keeps working.
//!
//! Soundness rests on the system being compatible: on `φⱼ ∧ φₖ` the two sides
//! must already agree. The type checker enforces this for every composite
//! through [`check_system`], together with the independence of the faces from
//! the composition dimension and the agreement with the base (TY.25, TY.18,
//! GL.4); the merge re-checks it before it fires. The split then picks either
//! one.

use std::rc::Rc;

use crate::arena::TermId;
use crate::core::{Failure, Kind, check_depth};
use crate::face::{Dim, Face, Solver};
use crate::value::{Closure, Env, Evaluator, Levels, Val, WallVal, env_cons_dim};

/// Evaluate `fsplit φ a b` (GL.3).
///
/// A face that the environment already decides selects a branch; otherwise the
/// split is stuck and both branches are evaluated, as walls are.
pub(crate) fn eval(
    evaluator: &mut Evaluator,
    face: TermId,
    left: TermId,
    right: TermId,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let decided = evaluator.eval_face_env(face, env, depth + 1)?;
    if decided.is_top() {
        return evaluator.eval(left, env, depth + 1);
    }
    if decided.is_bottom() {
        return evaluator.eval(right, env, depth + 1);
    }
    let left = evaluator.eval(left, env, depth + 1)?;
    let right = evaluator.eval(right, env, depth + 1)?;
    Ok(Rc::new(Val::FSplit {
        face: decided,
        left,
        right,
    }))
}

/// Restrict a stuck split along `level ↦ target`.
///
/// Restriction may decide the face, in which case the split disappears; this
/// is what makes the boundary equation `Glue|φₖ ≡ Eₖ(1)` hold definitionally.
pub(crate) fn restrict(
    evaluator: &mut Evaluator,
    face: &Face,
    left: &Rc<Val>,
    right: &Rc<Val>,
    level: usize,
    target: &Dim,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let face = face.substitute(level, target).ok_or_else(|| {
        Failure::new(
            crate::core::Kind::Inconclusive,
            "KN.3",
            "compound dimension substitution in a split face",
        )
    })?;
    let left = evaluator.restrict_dim(left, level, target, depth + 1)?;
    let right = evaluator.restrict_dim(right, level, target, depth + 1)?;
    if face.is_top() {
        return Ok(left);
    }
    if face.is_bottom() {
        return Ok(right);
    }
    Ok(Rc::new(Val::FSplit { face, left, right }))
}

/// Read a stuck split back to a term.
pub(crate) fn quote(
    evaluator: &mut Evaluator,
    levels: Levels,
    face: &Face,
    left: &Rc<Val>,
    right: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    let face = evaluator.quote_face_public(levels, face, depth + 1)?;
    let left = evaluator.quote(levels, left, depth + 1)?;
    let right = evaluator.quote(levels, right, depth + 1)?;
    Ok(evaluator.arena.fsplit(left, right, face))
}

/// Push an elimination through a stuck split.
///
/// Eliminations commute with a system: `fst (fsplit φ a b)` is
/// `fsplit φ (fst a) (fst b)`, and likewise for application and path
/// application. The face is unchanged, so the boundary equations survive.
pub(crate) fn map_branches(
    evaluator: &mut Evaluator,
    face: &Face,
    left: &Rc<Val>,
    right: &Rc<Val>,
    depth: u32,
    mut eliminate: impl FnMut(&mut Evaluator, &Rc<Val>) -> Result<Rc<Val>, Failure>,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let left = eliminate(evaluator, left)?;
    let right = eliminate(evaluator, right)?;
    Ok(Rc::new(Val::FSplit {
        face: face.clone(),
        left,
        right,
    }))
}

/// The side of a universe composition contributed by one wall.
struct Side {
    face: TermId,
    ty: TermId,
    equiv: TermId,
}

/// Composition in the universe over an arbitrary system (CCHM §7.1, GL.3).
///
/// ```text
/// comp^i U [φ₁ ↦ E₁, …, φₙ ↦ Eₙ] A0
///   = Glue [φ₁ ∨ … ∨ φₙ ↦ (T, f)] A0
///   T = fsplit φ₁ E₁(1) (… Eₙ(1))
///   f = fsplit φ₁ (pathToEquiv λi. E₁(1-i)) (… )
/// ```
///
/// `None` when a wall face depends on the composition dimension, which the
/// type checker rejects (TY.25) and the single-face `Glue` cannot express;
/// the caller then keeps the composite stuck.
pub(crate) fn universe_composition(
    evaluator: &mut Evaluator,
    family: TermId,
    walls: &[WallVal],
    base: TermId,
    env: &Env,
    depth: u32,
) -> Result<Option<Rc<Val>>, Failure> {
    check_depth(depth)?;
    let mut sides = Vec::with_capacity(walls.len());
    for wall in walls {
        if !is_independent(evaluator, wall.face.body, env, depth + 1)? {
            return Ok(None);
        }
        // An independent face equals its value at `i = 0`, which is written
        // without the composition dimension.
        let face = {
            let zero = evaluator.arena.d0();
            evaluator
                .arena
                .subst_dim(wall.face.body, 0, zero, depth + 1)?
        };
        let body = wall.term.body;
        let negated = {
            let dim = evaluator.arena.dvar(0);
            evaluator.arena.dnot(dim)
        };
        let reversed = evaluator.arena.subst_dim(body, 0, negated, depth + 1)?;
        let one = evaluator.arena.d1();
        let zero = evaluator.arena.d0();
        let at_one = evaluator.arena.subst_dim(body, 0, one, depth + 1)?;
        let at_zero = evaluator.arena.subst_dim(body, 0, zero, depth + 1)?;
        let line = crate::kan::Line { body: reversed };
        let equiv = crate::kan::path_to_equis_equiv(evaluator.arena, line, at_one, at_zero)?;
        sides.push(Side {
            face,
            ty: at_one,
            equiv,
        });
    }
    let closure = Closure {
        env: env.clone(),
        body: family,
    };
    if walls.len() > 1 && !system_is_compatible(evaluator, &closure, walls, depth + 1)? {
        return Ok(None);
    }
    let Some((last, rest)) = sides.split_last() else {
        return Ok(None);
    };
    // Off every face the glue never consults its type, so the innermost
    // fallback is the last side rather than a further split.
    let mut ty = last.ty;
    let mut equiv = last.equiv;
    for side in rest.iter().rev() {
        ty = evaluator.arena.fsplit(side.ty, ty, side.face);
        equiv = evaluator.arena.fsplit(side.equiv, equiv, side.face);
    }
    // The joined face is built after the splits: the format requires every
    // child of a node to have a strictly smaller index (FMT.5).
    let mut face = last.face;
    for side in rest.iter().rev() {
        face = evaluator.arena.face_or(side.face, face);
    }
    // The glue is written under the composition binder, so the base moves into
    // that context as well.
    let base = evaluator.arena.shift_dim(base, 0, 1, depth + 1)?;
    let glue = evaluator.arena.glue_type(face, ty, base, equiv);
    let under = env_cons_dim(Dim::zero(), env);
    Ok(Some(evaluator.eval(glue, &under, depth + 1)?))
}

/// Whether a wall face is independent of the composition dimension.
///
/// CCHM faces live in the context without `i`. The test is semantic, in the
/// face lattice: `φ ⇔ φ(i/0)`, so a face that only mentions `i` redundantly
/// passes and `(i = 0) ∨ (i = 1)` does not (TY.25). Order faces never pass.
fn is_independent(
    evaluator: &mut Evaluator,
    face: TermId,
    env: &Env,
    depth: u32,
) -> Result<bool, Failure> {
    let fresh = crate::value::dim_bound(env) as usize;
    let under = env_cons_dim(Dim::var(fresh), env);
    let face = evaluator.eval_face_env(face, &under, depth + 1)?;
    if face.has_order() {
        return Ok(false);
    }
    let at_zero = face.subst(fresh, false);
    let mut solver = Solver::new(1_000_000);
    Ok(solver.implies(&face, &at_zero)? && solver.implies(&at_zero, &face)?)
}

/// Restrict an environment by a conjunction of endpoint literals.
fn restrict_by(
    evaluator: &mut Evaluator,
    env: &Env,
    assignment: &[(usize, bool)],
    depth: u32,
) -> Result<Env, Failure> {
    let mut env = env.clone();
    for &(level, end) in assignment {
        let target = if end { Dim::one() } else { Dim::zero() };
        env = evaluator.restrict_env(&env, level, &target, depth + 1)?;
    }
    Ok(env)
}

/// The side conditions of `comp^i A [φₖ ↦ uₖ] a0` (CCHM §4.1).
///
/// Every face lives without `i` (TY.25), every wall starts at the base where
/// its face holds (TY.18), and two walls agree where both faces hold (GL.4).
/// The closures share the environment of the composite. Each side is
/// evaluated in the environment restricted by a DNF branch of its face, so a
/// wall that is only typed on its face is never computed off it.
pub(crate) fn check_system(
    evaluator: &mut Evaluator,
    family: &Closure,
    base: &Rc<Val>,
    walls: &[WallVal],
    depth: u32,
) -> Result<(), Failure> {
    check_depth(depth)?;
    let env = &family.env;
    let outer = Levels::new(crate::value::count_ord(env), crate::value::dim_bound(env));
    for wall in walls {
        if !is_independent(evaluator, wall.face.body, env, depth + 1)? {
            return Err(Failure::new(
                Kind::IllTyped,
                "TY.25",
                "a wall face depends on the composition dimension",
            ));
        }
        let start = env_cons_dim(Dim::zero(), env);
        let face = evaluator.eval_face_env(wall.face.body, &start, depth + 1)?;
        for assignment in face.branch_assignments() {
            let local = restrict_by(evaluator, &start, &assignment, depth + 1)?;
            let ty = evaluator.eval(family.body, &local, depth + 1)?;
            let at_zero = evaluator.eval(wall.term.body, &local, depth + 1)?;
            let mut expected = base.clone();
            for &(level, end) in &assignment {
                expected = evaluator.restrict(&expected, level, end, depth + 1)?;
            }
            if !evaluator.conv(outer, &ty, &at_zero, &expected, depth + 1)? {
                return Err(Failure::new(
                    Kind::IllTyped,
                    "TY.18",
                    "comp base does not agree with the wall on i=0",
                ));
            }
        }
    }
    if !system_is_compatible(evaluator, family, walls, depth + 1)? {
        return Err(Failure::new(
            Kind::IllTyped,
            "GL.4",
            "two walls disagree where their faces overlap",
        ));
    }
    Ok(())
}

/// Whether every two walls of a system agree where both faces hold (GL.4).
///
/// CCHM systems are partial elements, so the sides must be compatible on
/// their overlaps. Both sides are computed in the environment restricted by
/// each branch of the overlap, with the composition dimension standing as a
/// fresh variable, and compared in the family there. An order face is never
/// accepted.
fn system_is_compatible(
    evaluator: &mut Evaluator,
    family: &Closure,
    walls: &[WallVal],
    depth: u32,
) -> Result<bool, Failure> {
    check_depth(depth)?;
    let env = &family.env;
    let fresh = crate::value::dim_bound(env);
    let under = env_cons_dim(Dim::var(fresh as usize), env);
    let levels = Levels::new(crate::value::count_ord(env), fresh + 1);
    for (index, left) in walls.iter().enumerate() {
        for right in walls.iter().skip(index + 1) {
            let overlap = {
                let both = evaluator.arena.face_and(left.face.body, right.face.body);
                evaluator.eval_face_env(both, &under, depth + 1)?
            };
            if overlap.is_bottom() {
                continue;
            }
            if overlap.has_order() {
                return Ok(false);
            }
            for assignment in overlap.branch_assignments() {
                let local = restrict_by(evaluator, &under, &assignment, depth + 1)?;
                let ty = evaluator.eval(family.body, &local, depth + 1)?;
                let a = evaluator.eval(left.term.body, &local, depth + 1)?;
                let b = evaluator.eval(right.term.body, &local, depth + 1)?;
                if !evaluator.conv(levels, &ty, &a, &b, depth + 1)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Restrict the closures of a stuck composite without re-running its rules.
pub(crate) fn restrict_stuck(
    evaluator: &mut Evaluator,
    value: &Rc<Val>,
    level: usize,
    target: &Dim,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let Val::Comp {
        family,
        base,
        walls,
    } = &**value
    else {
        return evaluator.restrict_dim(value, level, target, depth + 1);
    };
    let mut restricted = Vec::with_capacity(walls.len());
    for wall in walls {
        restricted.push(WallVal {
            face: evaluator.restrict_closure(&wall.face, level, target, depth + 1)?,
            term: evaluator.restrict_closure(&wall.term, level, target, depth + 1)?,
        });
    }
    Ok(Rc::new(Val::Comp {
        family: evaluator.restrict_closure(family, level, target, depth + 1)?,
        base: evaluator.restrict_dim(base, level, target, depth + 1)?,
        walls: restricted,
    }))
}

/// Re-run the composition rules on a composite that a restriction rewrote.
///
/// Restriction can decide a wall face — the wall becomes the whole cube or
/// vanishes — and can turn a neutral family into a type former or a set, so a
/// composite that was stuck may now compute (CV.16): the discrete rule CV.15,
/// the top-wall rule and the type-directed rules all apply again. The family
/// and the walls of one composite close over one environment; the base value
/// joins it as the nearest ordinary entry. A composite that stays stuck is
/// only replaced when walls were dropped, so each restriction grows the
/// environment at most once per wall; an evaluation failure on a partial wall
/// keeps it stuck, which is sound.
pub(crate) fn resume(
    evaluator: &mut Evaluator,
    value: &Rc<Val>,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    check_depth(depth)?;
    let Val::Comp {
        family,
        base,
        walls,
    } = &**value
    else {
        return Ok(value.clone());
    };
    let env = crate::value::env_cons_ord(base.clone(), &family.env);
    let family_term = evaluator.arena.shift(family.body, 0, 1, depth + 1)?;
    let mut rest = evaluator.arena.walls_empty();
    for wall in walls.iter().rev() {
        let face = evaluator.arena.shift(wall.face.body, 0, 1, depth + 1)?;
        let term = evaluator.arena.shift(wall.term.body, 0, 1, depth + 1)?;
        rest = evaluator.arena.wall(face, term, rest);
    }
    let base_term = evaluator.arena.var(0);
    match evaluator.eval_comp(family_term, base_term, rest, &env, depth + 1) {
        Ok(result) => match &*result {
            Val::Comp { walls: kept, .. } if kept.len() == walls.len() => Ok(value.clone()),
            _ => Ok(result),
        },
        Err(failure) if failure.kind() == Kind::ResourceLimit => Err(failure),
        Err(_) => Ok(value.clone()),
    }
}

/// Present a stuck composition as a neutral so eliminations can proceed.
///
/// `comp^i A [φ ↦ u] a0` in a neutral family cannot reduce, yet it is a value
/// of `A(1)`; recording it as a neutral head keeps an elimination stuck instead
/// of failing (CV.13). Stuck HIT transports and eliminations are heads in the
/// same way (HIT.4).
pub(crate) fn stuck_head(
    evaluator: &mut Evaluator,
    value: &Rc<Val>,
    depth: u32,
) -> Result<Option<Rc<Val>>, Failure> {
    // The recorded type is the family's top face, or the motive at the
    // scrutinee for a stuck HIT elimination.
    let ty = match &**value {
        Val::Comp { family, .. } | Val::HTrans { family, .. } => {
            let environment = env_cons_dim(Dim::one(), &family.env);
            evaluator.eval(family.body, &environment, depth + 1).ok()
        }
        Val::HElim {
            motive, scrutinee, ..
        } => evaluator
            .eval_closure(motive, scrutinee.clone(), depth + 1)
            .ok(),
        _ => return Ok(None),
    };
    Ok(Some(Rc::new(Val::Ne(crate::value::Neutral {
        head: crate::value::Head::Stuck(value.clone()),
        spine: Vec::new(),
        ty,
    }))))
}
