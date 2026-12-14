//! Extension types over the interval type `Two`.
//!
//! The shape is a *type*, not a family of directed dimensions: an element of
//! `TExt(n, phi, A, walls)` is an ordinary function of `n` variables of type
//! `Two` whose boundary on `phi` is given by the walls. The forgetful map to
//! the function type is `lam t. h t`, which is exactly the inclusion
//! `hom ⊆ A^Two` used by the associativity proof; application is ordinary
//! substitution, so `(lam t. h t) u ≡ h u` holds on the nose.
//!
//! Topes reuse `ext::Tope`. A node is the *absolute ordinal level* of a shape
//! variable (`FIRST_COORDINATE + level`), so topes minted under different
//! abstractions stay comparable. Only shape variables and the two endpoints
//! may occur in an atom; anything else is rejected with `EX.11`.

use std::rc::Rc;

use crate::arena::{Tag, TermId};
use crate::core::{Failure, Kind, check_depth};
use crate::ext::{BOTTOM, FIRST_COORDINATE, TOP, Tope};
use crate::value::{
    Closure, Env, Evaluator, Head, Levels, Neutral, Spine, Val, WallVal, env_cons_ord,
};

/// Largest supported shape arity.
pub(crate) const MAX_ARITY: u32 = 3;
/// Largest supported ordinal level in a shape tope.
const MAX_LEVEL: u32 = 200;

fn shape_failure(message: &'static str) -> Failure {
    Failure::new(Kind::IllTyped, "EX.11", message)
}

/// Extend an environment with the arguments of a shape application, outermost
/// first (the first binder is the deepest).
pub(crate) fn push_shape(env: &Env, args: &[Rc<Val>]) -> Env {
    let mut env = env.clone();
    for arg in args {
        env = env_cons_ord(arg.clone(), &env);
    }
    env
}

/// Evaluate a closure over shape variables applied to `args`.
pub(crate) fn eval_at(
    ev: &mut Evaluator,
    closure: &Closure,
    args: &[Rc<Val>],
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let env = push_shape(&closure.env, args);
    ev.eval(closure.body, &env, depth + 1)
}

/// Whether every atom of the tope names a variable of the shape.
pub(crate) fn tope_in_scope(tope: &Tope, base: u32, arity: u8) -> bool {
    fn inside(node: u8, base: u32, arity: u8) -> bool {
        if node == BOTTOM || node == TOP {
            return true;
        }
        let level = u32::from(node - FIRST_COORDINATE);
        level >= base && level < base + u32::from(arity)
    }
    tope.branches()
        .iter()
        .flatten()
        .all(|(a, b)| inside(*a, base, arity) && inside(*b, base, arity))
}

/// Fresh neutral shape variables at levels `base .. base + arity`.
pub(crate) fn shape_vars(base: u32, arity: u8) -> Vec<Rc<Val>> {
    (0..u32::from(arity))
        .map(|k| crate::value::neutral_typed(base + k, Rc::new(Val::Two)))
        .collect()
}

fn node_of_shape(value: &Rc<Val>) -> Result<u8, Failure> {
    match &**value {
        Val::Two0 => Ok(BOTTOM),
        Val::Two1 => Ok(TOP),
        Val::Ne(neutral) => match &neutral.head {
            Head::Var(level) if neutral.spine.is_empty() && *level <= MAX_LEVEL => {
                Ok(FIRST_COORDINATE + *level as u8)
            }
            _ => Err(shape_failure(
                "a shape tope atom must be a shape variable or an endpoint",
            )),
        },
        _ => Err(shape_failure(
            "a shape tope atom must be a shape variable or an endpoint",
        )),
    }
}

/// Evaluate a tope over shape variables.
pub(crate) fn eval_tope_shape(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Tope, Failure> {
    check_depth(depth)?;
    ev.budget.spend(1)?;
    let node = ev.arena.node(id);
    match node.tag {
        Tag::TopeTop => Ok(Tope::top()),
        Tag::TopeBot => Ok(Tope::bottom()),
        Tag::TopeAnd => {
            let a = eval_tope_shape(ev, node.a, env, depth + 1)?;
            let b = eval_tope_shape(ev, node.b, env, depth + 1)?;
            Ok(a.and(&b))
        }
        Tag::TopeOr => {
            let a = eval_tope_shape(ev, node.a, env, depth + 1)?;
            let b = eval_tope_shape(ev, node.b, env, depth + 1)?;
            Ok(a.or(&b))
        }
        Tag::TopeLe => {
            let a = ev.eval(node.a, env, depth + 1)?;
            let b = ev.eval(node.b, env, depth + 1)?;
            Ok(Tope::atom(node_of_shape(&a)?, node_of_shape(&b)?))
        }
        _ => Err(shape_failure("not a shape tope")),
    }
}

/// Read a wall list into closures over the shape variables.
pub(crate) fn eval_walls(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Vec<WallVal>, Failure> {
    check_depth(depth)?;
    let mut walls = Vec::new();
    let mut cursor = id;
    loop {
        let node = ev.arena.node(cursor);
        match node.tag {
            Tag::WallsEmpty => return Ok(walls),
            Tag::Wall => {
                walls.push(WallVal {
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
            _ => return Err(shape_failure("malformed wall list")),
        }
    }
}

pub(crate) fn eval_text_type(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let node = ev.arena.node(id);
    let arity = node.a;
    if arity > MAX_ARITY {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "EX.11",
            "shape arity above three",
        ));
    }
    check_depth(depth)?;
    Ok(Rc::new(Val::TExt {
        arity: arity as u8,
        phi: Closure {
            env: env.clone(),
            body: node.b,
        },
        family: Closure {
            env: env.clone(),
            body: node.c,
        },
        walls: eval_walls(ev, node.d, env, depth + 1)?,
    }))
}

/// Evaluate a term list of shape arguments.
pub(crate) fn eval_terms(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Vec<Rc<Val>>, Failure> {
    let mut args = Vec::new();
    let mut cursor = id;
    loop {
        let node = ev.arena.node(cursor);
        match node.tag {
            Tag::TermsNil => return Ok(args),
            Tag::TermsCons => {
                args.push(ev.eval(node.a, env, depth + 1)?);
                cursor = node.b;
            }
            _ => return Err(shape_failure("malformed shape argument list")),
        }
    }
}

pub(crate) fn eval_text_app(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let function = ev.eval(ev.arena.node(id).a, env, depth + 1)?;
    let args = eval_terms(ev, ev.arena.node(id).b, env, depth + 1)?;
    apply_text(ev, &function, args, depth + 1)
}

/// Apply an extension element to shape arguments.
pub(crate) fn apply_text(
    ev: &mut Evaluator,
    function: &Rc<Val>,
    args: Vec<Rc<Val>>,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    match &**function {
        Val::TExtLam { arity, body } => {
            if usize::from(*arity) != args.len() {
                return Err(shape_failure("shape application arity mismatch"));
            }
            eval_at(ev, body, &args, depth)
        }
        Val::Ne(neutral) => {
            // A wall whose face holds at these arguments computes the boundary.
            if let Some(ty) = &neutral.ty
                && let Val::TExt { arity, walls, .. } = &**ty
                && usize::from(*arity) == args.len()
            {
                for wall in walls {
                    let env = push_shape(&wall.face.env, &args);
                    let face = eval_tope_shape(ev, wall.face.body, &env, depth + 1)?;
                    if face.is_top() {
                        return eval_at(ev, &wall.term, &args, depth + 1);
                    }
                }
            }
            let mut spine = neutral.spine.clone();
            spine.push(Spine::TExtApp { args });
            Ok(Rc::new(Val::Ne(Neutral {
                head: neutral.head.clone(),
                spine,
                ty: neutral.ty.clone(),
            })))
        }
        _ => Err(shape_failure("shape application of a non-element")),
    }
}

pub(crate) fn quote_tope_shape(ev: &mut Evaluator, tope: &Tope, ord: u32) -> TermId {
    let mut disjunction: Option<TermId> = None;
    for branch in tope.branches() {
        let mut conjunction: Option<TermId> = None;
        for (a, b) in branch {
            let left = quote_shape_node(ev, ord, *a);
            let right = quote_shape_node(ev, ord, *b);
            let atom = ev.arena.tope_le(left, right);
            conjunction = Some(match conjunction {
                None => atom,
                Some(previous) => ev.arena.tope_and(previous, atom),
            });
        }
        let clause = match conjunction {
            Some(term) => term,
            None => ev.arena.tope_top(),
        };
        disjunction = Some(match disjunction {
            None => clause,
            Some(previous) => ev.arena.tope_or(previous, clause),
        });
    }
    match disjunction {
        Some(term) => term,
        None => ev.arena.tope_bot(),
    }
}

fn quote_shape_node(ev: &mut Evaluator, ord: u32, node: u8) -> TermId {
    match node {
        BOTTOM => ev.arena.two0(),
        TOP => ev.arena.two1(),
        _ => {
            let level = u32::from(node - FIRST_COORDINATE);
            ev.arena.var(ord - 1 - level)
        }
    }
}

pub(crate) fn quote_text(
    ev: &mut Evaluator,
    levels: Levels,
    value: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    let Val::TExt {
        arity,
        phi,
        family,
        walls,
    } = &**value
    else {
        return Err(crate::arena::internal("IN.11: quote of a non-shape type"));
    };
    let inner = Levels::new(levels.ord + u32::from(*arity), levels.dim);
    let vars = shape_vars(levels.ord, *arity);
    let phi = {
        let env = push_shape(&phi.env, &vars);
        let tope = eval_tope_shape(ev, phi.body, &env, depth + 1)?;
        quote_tope_shape(ev, &tope, inner.ord)
    };
    let family_value = eval_at(ev, family, &vars, depth + 1)?;
    let family = ev.quote(inner, &family_value, depth + 1)?;
    let mut rest = ev.arena.walls_empty();
    for wall in walls.iter().rev() {
        let face = {
            let env = push_shape(&wall.face.env, &vars);
            let tope = eval_tope_shape(ev, wall.face.body, &env, depth + 1)?;
            quote_tope_shape(ev, &tope, inner.ord)
        };
        let term_value = eval_at(ev, &wall.term, &vars, depth + 1)?;
        let term = ev.quote(inner, &term_value, depth + 1)?;
        rest = ev.arena.wall(face, term, rest);
    }
    Ok(ev.arena.text(u32::from(*arity), phi, family, rest))
}

pub(crate) fn quote_text_lam(
    ev: &mut Evaluator,
    levels: Levels,
    value: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    let Val::TExtLam { arity, body } = &**value else {
        return Err(crate::arena::internal(
            "IN.12: quote of a non-shape element",
        ));
    };
    let inner = Levels::new(levels.ord + u32::from(*arity), levels.dim);
    let vars = shape_vars(levels.ord, *arity);
    let body_value = eval_at(ev, body, &vars, depth + 1)?;
    let body = ev.quote(inner, &body_value, depth + 1)?;
    Ok(ev.arena.text_lam(u32::from(*arity), body))
}

pub(crate) fn restrict_text(
    ev: &mut Evaluator,
    value: &Rc<Val>,
    level: usize,
    target: &crate::face::Dim,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    match &**value {
        Val::TExt {
            arity,
            phi,
            family,
            walls,
        } => {
            let mut restricted = Vec::with_capacity(walls.len());
            for wall in walls {
                restricted.push(WallVal {
                    face: ev.restrict_closure(&wall.face, level, target, depth + 1)?,
                    term: ev.restrict_closure(&wall.term, level, target, depth + 1)?,
                });
            }
            Ok(Rc::new(Val::TExt {
                arity: *arity,
                phi: ev.restrict_closure(phi, level, target, depth + 1)?,
                family: ev.restrict_closure(family, level, target, depth + 1)?,
                walls: restricted,
            }))
        }
        Val::TExtLam { arity, body } => Ok(Rc::new(Val::TExtLam {
            arity: *arity,
            body: ev.restrict_closure(body, level, target, depth + 1)?,
        })),
        _ => Err(crate::arena::internal(
            "IN.13: restriction of a non-shape value",
        )),
    }
}

pub(crate) fn conv_text(
    ev: &mut Evaluator,
    levels: Levels,
    ty: &Rc<Val>,
    a: &Rc<Val>,
    b: &Rc<Val>,
    depth: u32,
) -> Result<bool, Failure> {
    let Val::TExt { arity, family, .. } = &**ty else {
        return Ok(false);
    };
    let vars = shape_vars(levels.ord, *arity);
    let fa = apply_text(ev, a, vars.clone(), depth + 1)?;
    let fb = apply_text(ev, b, vars, depth + 1)?;
    let inner = Levels::new(levels.ord + u32::from(*arity), levels.dim);
    let family_at = eval_at(ev, family, &shape_vars(levels.ord, *arity), depth + 1)?;
    ev.conv(inner, &family_at, &fa, &fb, depth + 1)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn conv_text_type(
    ev: &mut Evaluator,
    levels: Levels,
    first_arity: u8,
    second_arity: u8,
    first_family: &Closure,
    second_family: &Closure,
    a: &Rc<Val>,
    b: &Rc<Val>,
    depth: u32,
) -> Result<bool, Failure> {
    if first_arity != second_arity {
        return Ok(false);
    }
    let arity = first_arity;
    let vars = shape_vars(levels.ord, arity);
    let inner = Levels::new(levels.ord + u32::from(arity), levels.dim);
    let family_a = eval_at(ev, first_family, &vars, depth + 1)?;
    let family_b = eval_at(ev, second_family, &vars, depth + 1)?;
    if !ev.conv_type(inner, &family_a, &family_b, depth + 1)? {
        return Ok(false);
    }
    let (
        Val::TExt {
            phi: p1, walls: w1, ..
        },
        Val::TExt {
            phi: p2, walls: w2, ..
        },
    ) = (&**a, &**b)
    else {
        return Ok(false);
    };
    if w1.len() != w2.len() {
        return Ok(false);
    }
    let tope_of = |ev: &mut Evaluator, closure: &Closure, depth: u32| -> Result<Tope, Failure> {
        let env = push_shape(&closure.env, &shape_vars(levels.ord, arity));
        eval_tope_shape(ev, closure.body, &env, depth)
    };
    if tope_of(ev, p1, depth + 1)? != tope_of(ev, p2, depth + 1)? {
        return Ok(false);
    }
    for (x, y) in w1.iter().zip(w2) {
        if tope_of(ev, &x.face, depth + 1)? != tope_of(ev, &y.face, depth + 1)? {
            return Ok(false);
        }
        let term_x = eval_at(ev, &x.term, &vars, depth + 1)?;
        let term_y = eval_at(ev, &y.term, &vars, depth + 1)?;
        if !ev.conv(inner, &family_a, &term_x, &term_y, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Shape topes are stored over absolute ordinal levels, so assuming one needs
/// no shift; the helper documents that and is the single place to change if the
/// representation ever changes.
pub(crate) fn shift_tope(tope: &Tope, _start: u32) -> Tope {
    tope.clone()
}

/// Pointwise composition in a shape type.
///
/// ```text
/// comp^i TExt(n, phi, A, walls) [psi |-> w] f0
///   = text-lam (v..) . comp^i A [psi |-> w(i) v] (f0 v)
/// ```
///
/// Returns `None` when the type mentions the composition dimension, in which
/// case the caller keeps the stuck composition.
pub(crate) fn text_comp(
    ev: &mut Evaluator,
    family: TermId,
    base: TermId,
    walls: TermId,
    env: &Env,
    depth: u32,
) -> Result<Option<Rc<Val>>, Failure> {
    let node = ev.arena.node(family);
    let arity = node.a;
    if arity > MAX_ARITY || ev.mentions_dim(family, 0, 0, depth + 1)? {
        return Ok(None);
    }
    // The shape variables of the generated abstraction: the first binder is the
    // deepest, so it has de Bruijn index `arity - 1`.
    let mut args = ev.arena.terms_nil();
    for k in (0..arity).rev() {
        let variable = ev.arena.var(arity - 1 - k);
        args = ev.arena.terms_cons(variable, args);
    }
    let family_body = ev.arena.shift(node.c, 0, arity, depth + 1)?;
    let base_shifted = ev.arena.shift(base, 0, arity, depth + 1)?;
    let base_applied = ev.arena.text_app(base_shifted, args);
    let mut raw = Vec::new();
    let mut cursor = walls;
    loop {
        let wall = ev.arena.node(cursor);
        match wall.tag {
            Tag::WallsEmpty => break,
            Tag::Wall => {
                raw.push((wall.a, wall.b));
                cursor = wall.c;
            }
            _ => return Err(shape_failure("malformed wall list")),
        }
    }
    let mut rest = ev.arena.walls_empty();
    for (face, term) in raw.iter().rev() {
        let face = ev.arena.shift(*face, 0, arity, depth + 1)?;
        let term = ev.arena.shift(*term, 0, arity, depth + 1)?;
        let term = ev.arena.text_app(term, args);
        rest = ev.arena.wall(face, term, rest);
    }
    let inner = ev.arena.comp(family_body, base_applied, rest);
    let term = ev.arena.text_lam(arity, inner);
    Ok(Some(ev.eval(term, env, depth + 1)?))
}

/// Project a stuck tope-disjunction elimination along an assumed tope.
pub(crate) fn project(value: &Rc<Val>, assumption: &Tope) -> Rc<Val> {
    if let Val::RecOr {
        sort: _,
        phi,
        psi,
        left,
        right,
    } = &**value
    {
        if matches!(crate::recor::entails(assumption, phi), Some(true)) {
            return left.clone();
        }
        if matches!(crate::recor::entails(assumption, psi), Some(true)) {
            return right.clone();
        }
    }
    value.clone()
}

/// Compare two values under an assumed tope.
pub(crate) fn conv_under_assumption(
    ev: &mut Evaluator,
    levels: Levels,
    ty: &Rc<Val>,
    a: &Rc<Val>,
    b: &Rc<Val>,
    assumption: &Tope,
    depth: u32,
) -> Result<bool, Failure> {
    let a = project(a, assumption);
    let b = project(b, assumption);
    ev.conv(levels, ty, &a, &b, depth + 1)
}
