//! Directed features added with the second directed pass.
//!
//! Two rules live here: pointwise composition at extension types (KN.9), which
//! makes `Ext` Kan so that paths can be concatenated in arrow types, and
//! tope-disjunction elimination (EX.10, Riehl-Shulman `fig:tope-or`) together
//! with the validity decision that keeps it sound under total-function
//! semantics.

use std::rc::Rc;

use crate::arena::{Node, Tag, TermId};
use crate::core::{Failure, Kind};
use crate::ext::{BOTTOM, TOP, Tope};
use crate::value::{Env, Evaluator, Levels, Sort, Val};

/// Whether `goal` holds at every point where `assumption` holds.
///
/// Only the variables that actually occur are enumerated: a valuation ranks
/// them in a chain with `0` least and `1` greatest, and a positive order atom
/// holds exactly when its left rank is below its right rank. Every model of the
/// strict interval induces such a valuation, so the `(arity + 2) ^ arity`
/// enumeration decides entailment. `None` when too many variables occur.
pub(crate) fn entails(assumption: &Tope, goal: &Tope) -> Option<bool> {
    let mut nodes: Vec<u8> = Vec::new();
    for branch in assumption.branches().iter().chain(goal.branches().iter()) {
        for (a, b) in branch {
            for node in [*a, *b] {
                if node != BOTTOM && node != TOP && !nodes.contains(&node) {
                    nodes.push(node);
                }
            }
        }
    }
    let arity = nodes.len();
    if arity > 8 {
        return None;
    }
    let span = arity + 2;
    let rank = |ranks: &[usize], node: u8| -> usize {
        match node {
            BOTTOM => 0,
            TOP => span - 1,
            other => {
                let index = nodes.iter().position(|n| *n == other).expect("listed");
                ranks[index]
            }
        }
    };
    let holds = |ranks: &[usize], tope: &Tope| {
        tope.branches().iter().any(|branch| {
            branch
                .iter()
                .all(|(a, b)| rank(ranks, *a) <= rank(ranks, *b))
        })
    };
    let mut digits = vec![0usize; arity];
    loop {
        if holds(&digits, assumption) && !holds(&digits, goal) {
            return Some(false);
        }
        let mut position = 0;
        loop {
            if position == arity {
                return Some(true);
            }
            if digits[position] + 1 < span {
                digits[position] += 1;
                break;
            }
            digits[position] = 0;
            position += 1;
        }
    }
}

/// Substitute one coordinate by another coordinate.
pub(crate) fn substitute_node(tope: &Tope, from: u8, to: u8) -> Tope {
    let branches = tope
        .branches()
        .iter()
        .map(|branch| {
            branch
                .iter()
                .map(|(a, b)| {
                    (
                        if *a == from { to } else { *a },
                        if *b == from { to } else { *b },
                    )
                })
                .collect()
        })
        .collect();
    Tope::normalize(branches)
}

/// Pointwise composition in an extension type (KN.9).
///
/// ```text
/// comp^i Ext(n, phi, A, ws) [psi |-> w] f0
///   = ext-lam (d1..dn). comp^i A [psi |-> w(i) d] (f0 d)
/// ```
///
/// Returns `None` when the family depends on the composition dimension, in
/// which case the caller keeps the stuck composition.
pub(crate) fn ext_comp(
    ev: &mut Evaluator,
    family: TermId,
    base: TermId,
    walls: TermId,
    env: &Env,
    depth: u32,
) -> Result<Option<Rc<Val>>, Failure> {
    let node = ev.arena.node(family);
    let arity = node.a;
    if arity > 3 || ev.mentions_dim(family, 0, 0, depth + 1)? {
        return Ok(None);
    }
    let mut dims = ev.arena.dims_nil();
    for k in 0..arity {
        let dim = ev.arena.dvar(k);
        dims = ev.arena.dims_cons(dim, dims);
    }
    let family_body = ev.arena.shift_dim(node.c, 1, arity, depth + 1)?;
    let base_shifted = ev.arena.shift_dim(base, 0, arity, depth + 1)?;
    let base_applied = ev.arena.ext_app(base_shifted, dims);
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
            _ => {
                return Err(Failure::new(Kind::IllTyped, "KN.2", "malformed wall list"));
            }
        }
    }
    let mut rest = ev.arena.walls_empty();
    for (face, term) in raw.iter().rev() {
        let face = ev.arena.shift_dim(*face, 1, arity, depth + 1)?;
        let term = ev.arena.shift_dim(*term, 1, arity, depth + 1)?;
        let term = ev.arena.ext_app(term, dims);
        rest = ev.arena.wall(face, term, rest);
    }
    let inner = ev.arena.comp(family_body, base_applied, rest);
    let term = ev.arena.ext_lam(arity, inner);
    Ok(Some(ev.eval(term, env, depth + 1)?))
}

/// The value of a tope-disjunction elimination: a decided branch, or a stuck
/// canonical form.
pub(crate) fn value(sort: Sort, phi: Tope, psi: Tope, left: Rc<Val>, right: Rc<Val>) -> Rc<Val> {
    if phi.is_top() {
        return left;
    }
    if psi.is_top() {
        return right;
    }
    if Rc::ptr_eq(&left, &right) && phi.or(&psi).is_top() {
        return left;
    }
    Rc::new(Val::RecOr {
        sort,
        phi,
        psi,
        left,
        right,
    })
}

/// Evaluate the two topes of a disjunction elimination over the given sort.
fn eval_topos(
    ev: &mut Evaluator,
    node: Node,
    env: &Env,
    sort: Sort,
    depth: u32,
) -> Result<(Tope, Tope), Failure> {
    let count = match sort {
        Sort::Dim => crate::value::count_dim(env),
        Sort::Shape => crate::value::count_ord(env),
    };
    if count > 200 {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "EX.10",
            "rec-or under too many bound variables",
        ));
    }
    let arity = count as u8;
    let phi = match sort {
        Sort::Dim => crate::ext::eval_tope(ev, node.a, env, 0, arity, depth + 1)?,
        Sort::Shape => crate::text::eval_tope_shape(ev, node.a, env, depth + 1)?,
    };
    let psi = match sort {
        Sort::Dim => crate::ext::eval_tope(ev, node.b, env, 0, arity, depth + 1)?,
        Sort::Shape => crate::text::eval_tope_shape(ev, node.b, env, depth + 1)?,
    };
    Ok((phi, psi))
}

/// Evaluate `(rec-or phi psi a b)` in `env`.
pub(crate) fn eval_rec_or(
    ev: &mut Evaluator,
    node: Node,
    env: &Env,
    depth: u32,
    sort: Sort,
) -> Result<Rc<Val>, Failure> {
    let (phi, psi) = eval_topos(ev, node, env, sort, depth)?;
    let left = ev.eval(node.c, env, depth + 1)?;
    let right = ev.eval(node.d, env, depth + 1)?;
    Ok(value(sort, phi, psi, left, right))
}

/// Restrict a stuck tope-disjunction elimination at one dimension.
pub(crate) fn restrict_rec_or(
    ev: &mut Evaluator,
    stuck: &Rc<Val>,
    level: usize,
    target: &crate::face::Dim,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let Val::RecOr {
        sort,
        phi,
        psi,
        left,
        right,
    } = &**stuck
    else {
        return Err(crate::arena::internal("IN.9: restriction of a non-rec-or"));
    };
    if level > 200 {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "EX.10",
            "rec-or restricted at an unsupported dimension level",
        ));
    }
    let coordinate = level as u8;
    let shift = |tope: &Tope| -> Result<Tope, Failure> {
        if target.is_zero() {
            Ok(tope.substitute(coordinate, false))
        } else if target.is_one() {
            Ok(tope.substitute(coordinate, true))
        } else if let Some(other) = target.as_var() {
            if other > 200 {
                return Err(Failure::new(
                    Kind::ResourceLimit,
                    "EX.10",
                    "rec-or identified with an unsupported dimension level",
                ));
            }
            Ok(substitute_node(tope, coordinate, other as u8))
        } else {
            Err(Failure::new(
                Kind::Inconclusive,
                "KN.3",
                "compound dimension substitution in a rec-or tope",
            ))
        }
    };
    let phi = shift(phi)?;
    let psi = shift(psi)?;
    let left = ev.restrict_dim(left, level, target, depth + 1)?;
    let right = ev.restrict_dim(right, level, target, depth + 1)?;
    Ok(value(*sort, phi, psi, left, right))
}

/// Read a stuck tope-disjunction elimination back to a term.
pub(crate) fn quote_rec_or(
    ev: &mut Evaluator,
    levels: Levels,
    stuck: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    let Val::RecOr {
        sort,
        phi,
        psi,
        left,
        right,
    } = &**stuck
    else {
        return Err(crate::arena::internal("IN.10: quote of a non-rec-or"));
    };
    if levels.dim > 200 {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "EX.10",
            "rec-or quoted under more than 200 bound dimensions",
        ));
    }
    let (phi, psi) = match sort {
        Sort::Dim => (
            crate::ext::quote_tope(ev, phi, levels.dim as u8),
            crate::ext::quote_tope(ev, psi, levels.dim as u8),
        ),
        Sort::Shape => (
            crate::text::quote_tope_shape(ev, phi, levels.ord),
            crate::text::quote_tope_shape(ev, psi, levels.ord),
        ),
    };
    let left = ev.quote(levels, left, depth + 1)?;
    let right = ev.quote(levels, right, depth + 1)?;
    Ok(match sort {
        Sort::Dim => ev.arena.rec_or(phi, psi, left, right),
        Sort::Shape => ev.arena.srec_or(phi, psi, left, right),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext::{BOTTOM, FIRST_COORDINATE, TOP};

    #[test]
    fn validity_of_tope_disjunctions() {
        // Totality makes `x <= 0 or 0 <= x` hold everywhere.
        let split = Tope::atom(FIRST_COORDINATE, BOTTOM).or(&Tope::atom(BOTTOM, FIRST_COORDINATE));
        assert_eq!(entails(&Tope::top(), &split), Some(true));
        // `x <= 0 or 1 <= x` fails at an interior point.
        let boundary = Tope::atom(FIRST_COORDINATE, BOTTOM).or(&Tope::atom(TOP, FIRST_COORDINATE));
        assert_eq!(entails(&Tope::top(), &boundary), Some(false));
        // Two coordinates are always comparable.
        let ordered = Tope::atom(2, 3).or(&Tope::atom(3, 2));
        assert_eq!(entails(&Tope::top(), &ordered), Some(true));
        // No valuation satisfies the empty disjunction.
        assert_eq!(entails(&Tope::top(), &Tope::bottom()), Some(false));
        assert_eq!(entails(&Tope::top(), &Tope::top()), Some(true));
        // The constants keep `0` strictly below `1`.
        assert_eq!(entails(&Tope::top(), &Tope::atom(TOP, BOTTOM)), Some(false));
        assert_eq!(entails(&Tope::top(), &Tope::atom(BOTTOM, TOP)), Some(true));
    }
}
