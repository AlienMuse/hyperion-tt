#![allow(dead_code)]

//! Meta-level Kan constructions.
//!
//! These builders construct core terms that the front end cannot express:
//! dimension-abstractions used inside composition rules. They follow CCHM
//! §4.5 and Agda's `Agda.Builtin.Cubical.Equiv`.

use crate::arena::{Arena, TermId};
use crate::core::Failure;

/// A line of types `P`, closed except for its own dimension binder at
/// de Bruijn index zero.
#[derive(Clone, Copy)]
pub(crate) struct Line {
    pub(crate) body: TermId,
}

impl Line {
    pub(crate) fn at_endpoint(&self, arena: &mut Arena, end: bool) -> Result<TermId, Failure> {
        let dim = if end { arena.d1() } else { arena.d0() };
        arena.subst_dim(self.body, 0, dim, 0)
    }
}

/// `f x = comp^i P(i) [] x`.
pub(crate) fn forward_map(arena: &mut Arena, line: Line) -> Result<TermId, Failure> {
    let x = arena.var(0);
    let empty = arena.walls_empty();
    // The family may mention ambient ordinary variables; they move up one
    // binder under the generated lambda.
    let family = arena.shift(line.body, 0, 1, 0)?;
    let body = arena.comp(family, x, empty);
    Ok(arena.lam(body))
}

/// `g y = comp^i P(~i) [] y`.
pub(crate) fn inverse_map(arena: &mut Arena, line: Line) -> Result<TermId, Failure> {
    let negated = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    let shifted = arena.shift(line.body, 0, 1, 0)?;
    let family = arena.subst_dim(shifted, 0, negated, 0)?;
    let y = arena.var(0);
    let empty = arena.walls_empty();
    let body = arena.comp(family, y, empty);
    Ok(arena.lam(body))
}

/// `u i x = transp (λ j. P(i ∧ j)) (~i) x`: composition over `i ∧ j` with the
/// constancy wall on `i = 0`. `u(0) x = x`, `u(1) x = f x`.
pub(crate) fn u(arena: &mut Arena, line: Line, i_index: u32, x: TermId) -> Result<TermId, Failure> {
    let i = arena.dvar(i_index + 1);
    let j = arena.dvar(0);
    let index = arena.dand(i, j);
    let embedded = arena.shift_dim(line.body, 0, i_index + 1, 0)?;
    let family = arena.subst_dim(embedded, i_index + 1, index, 0)?;
    // The wall on `i = 0`, where `P(i ∧ j) = P(0)` is the type of `x`.
    let face = arena.face_eq(i_index + 1, 0);
    let wall = arena.shift_dim(x, 0, 1, 0)?;
    let empty = arena.walls_empty();
    let walls = arena.wall(face, wall, empty);
    Ok(arena.comp(family, x, walls))
}

/// `v i y = transp (λ j. P(i ∨ ¬j)) i y`: `v(0) y = g y`, `v(1) y = y`.
pub(crate) fn v(arena: &mut Arena, line: Line, i_index: u32, y: TermId) -> Result<TermId, Failure> {
    let i = arena.dvar(i_index + 1);
    let j = arena.dvar(0);
    let nj = arena.dnot(j);
    let index = arena.dor(i, nj);
    let embedded = arena.shift_dim(line.body, 0, i_index + 1, 0)?;
    let family = arena.subst_dim(embedded, i_index + 1, index, 0)?;
    // The wall on `i = 1`, where `P(i ∨ ¬j) = P(1)` is the type of `y`.
    let face = arena.face_eq(i_index + 1, 1);
    let wall = arena.shift_dim(y, 0, 1, 0)?;
    let empty = arena.walls_empty();
    let walls = arena.wall(face, wall, empty);
    Ok(arena.comp(family, y, walls))
}

/// `u(~i) x = transp (λ j. P(~i ∧ j)) i x`.
pub(crate) fn u_neg(
    arena: &mut Arena,
    line: Line,
    i_index: u32,
    x: TermId,
) -> Result<TermId, Failure> {
    let i = arena.dvar(i_index + 1);
    let j = arena.dvar(0);
    let ni = arena.dnot(i);
    let index = arena.dand(ni, j);
    let embedded = arena.shift_dim(line.body, 0, i_index + 1, 0)?;
    let family = arena.subst_dim(embedded, i_index + 1, index, 0)?;
    let face = arena.face_eq(i_index + 1, 1);
    let wall = arena.shift_dim(x, 0, 1, 0)?;
    let empty = arena.walls_empty();
    let walls = arena.wall(face, wall, empty);
    Ok(arena.comp(family, x, walls))
}

/// `v(~i) y = transp (λ j. P(¬i ∨ ¬j)) (~i) y`.
pub(crate) fn v_neg(
    arena: &mut Arena,
    line: Line,
    i_index: u32,
    y: TermId,
) -> Result<TermId, Failure> {
    let i = arena.dvar(i_index + 1);
    let j = arena.dvar(0);
    let ni = arena.dnot(i);
    let nj = arena.dnot(j);
    let index = arena.dor(ni, nj);
    let embedded = arena.shift_dim(line.body, 0, i_index + 1, 0)?;
    let family = arena.subst_dim(embedded, i_index + 1, index, 0)?;
    let face = arena.face_eq(i_index + 1, 0);
    let wall = arena.shift_dim(y, 0, 1, 0)?;
    let empty = arena.walls_empty();
    let walls = arena.wall(face, wall, empty);
    Ok(arena.comp(family, y, walls))
}

/// Homogeneous composition: `comp` over a constant type.
pub(crate) fn hcomp(
    arena: &mut Arena,
    ty: TermId,
    base: TermId,
    walls: TermId,
) -> Result<TermId, Failure> {
    // `walls` must already be built as if under the fresh composition
    // dimension (its index is zero there); only the constant family has to be
    // moved under the binder.
    let family = arena.shift_dim(ty, 0, 1, 0)?;
    Ok(arena.comp(family, base, walls))
}

/// `fill^i A [φ ↦ u] a0`, as a term in the context of `A`.
///
/// The family and walls refer to their dimension at index zero; the base is
/// in the surrounding context.
pub(crate) fn fill_term(
    arena: &mut Arena,
    family: TermId,
    base: TermId,
    walls: TermId,
) -> Result<TermId, Failure> {
    // Under the fresh composition dimension j, the fill dimension i is at
    // index 1 and j is at index 0. Substitute i := i ∧ j everywhere.
    let shifted_family = arena.shift_dim(family, 0, 1, 0)?;
    let shifted_walls = arena.shift_dim(walls, 0, 1, 0)?;
    let i = arena.dvar(1);
    let j = arena.dvar(0);
    let height = arena.dand(i, j);
    let family = arena.subst_dim(shifted_family, 1, height, 0)?;
    let walls = arena.subst_dim(shifted_walls, 1, height, 0)?;
    let face = arena.face_eq_term(i, false, 0)?;
    let side = arena.shift_dim(base, 0, 1, 0)?;
    let walls = arena.wall(face, side, walls);
    Ok(arena.comp(family, base, walls))
}

/// `ω0 j = comp ~E (sys x0) (β0 (~j))`: the tentative A-component at the
/// reversed line, as a term with a free dimension `j` at index zero.
pub(crate) fn omega0(
    arena: &mut Arena,
    line: Line,
    x: TermId,
    beta: TermId,
    y: TermId,
) -> Result<TermId, Failure> {
    // family: P(~i), under the composition binder i.
    let neg = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    let family = arena.subst_dim(line.body, 0, neg, 0)?;
    // base: β(~j), in the context with j free.
    let base_dim = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    let base = arena.path_app(beta, base_dim);
    // walls under i: j is index 1; i is index 0.
    let j = arena.dvar(1);
    let face0 = arena.face_eq_term(j, false, 0)?;
    let face1 = arena.face_eq_term(j, true, 0)?;
    let v = v_neg(arena, line, 0, y)?;
    let u = u_neg(arena, line, 0, x)?;
    let empty = arena.walls_empty();
    let rest = arena.wall(face1, u, empty);
    let walls = arena.wall(face0, v, rest);
    Ok(arena.comp(family, base, walls))
}

/// `hfill` of the `ω` system: a line in a fresh dimension `t` from `g y` to
/// `ω`. The result is a term in a context where `t` is at index zero and the
/// path dimension `k` is at `k_index`; inside the composition binder `k`
/// moves to `k_index + 1`.
pub(crate) fn theta(
    arena: &mut Arena,
    a_ty: TermId,
    omega0: TermId,
    omega1: TermId,
    g_y: TermId,
    k_index: u32,
) -> Result<TermId, Failure> {
    let family = arena.shift_dim(a_ty, 0, 1, 0)?;
    let j = arena.dvar(0);
    let t = arena.dvar(1);
    let k = arena.dvar(k_index + 1);
    let k0 = arena.face_eq_term(k, false, 0)?;
    let k1 = arena.face_eq_term(k, true, 0)?;
    let t1 = arena.face_eq_term(t, true, 0)?;
    let t0 = arena.face_eq_term(t, false, 0)?;
    let first_left = arena.face_and(k0, t1);
    let first_right = arena.face_and(k1, t1);
    let height = arena.dand(t, j);
    let first = arena.subst_dim(omega0, 0, height, 0)?;
    let second = arena.subst_dim(omega1, 0, height, 0)?;
    let base = arena.shift_dim(g_y, 0, 1, 0)?;
    let empty = arena.walls_empty();
    let rest = arena.wall(t0, base, empty);
    let rest = arena.wall(first_right, second, rest);
    let walls = arena.wall(first_left, first, rest);
    Ok(arena.comp(family, base, walls))
}

/// `γ : (y : B) -> Path B (g y) (f (g y))`,
/// `γ y j = comp^i P [j=0 ↦ v(~i) y, j=1 ↦ u(~i) (g y)] (g y)`.
pub(crate) fn gamma(
    arena: &mut Arena,
    line: Line,
    forward: TermId,
    inverse: TermId,
    inverse_ty: TermId,
) -> Result<TermId, Failure> {
    let _ = forward;
    // lam y. plam j. comp^i ...
    let y = arena.var(0);
    // `inverse` and its type may mention ambient ordinary variables; they move
    // up one binder under the generated lambda.
    let inverse_under = arena.shift(inverse, 0, 1, 0)?;
    let inverse_ty_under = arena.shift(inverse_ty, 0, 1, 0)?;
    let annotated = arena.ann(inverse_under, inverse_ty_under);
    let g_y = arena.app(annotated, y);
    // base: g y under the fresh path dimension j
    let base = arena.shift_dim(g_y, 0, 1, 0)?;
    // walls are under j then i: i is index 0, j is index 1.
    // The family and walls may mention ambient ordinary variables; they move
    // up one binder under the generated lambda.
    let line_under = Line {
        body: arena.shift(line.body, 0, 1, 0)?,
    };
    let v = v(arena, line_under, 0, y)?;
    let u = u(arena, line_under, 0, g_y)?;
    let j = arena.dvar(1);
    let face0 = arena.face_eq_term(j, false, 0)?;
    let face1 = arena.face_eq_term(j, true, 0)?;
    let empty = arena.walls_empty();
    let rest = arena.wall(face1, u, empty);
    let walls = arena.wall(face0, v, rest);
    let body = arena.comp(line_under.body, base, walls);
    let path = arena.path_lam(body);
    Ok(arena.lam(path))
}

// ---------------------------------------------------------------------------
// Meta-level types: fiber, isContr, isEquiv, Equiv.
//
// All constructors take their arguments in the ambient ordinary context and
// shift them under the binders they generate.
// ---------------------------------------------------------------------------

/// `fiber f y = Σ(x : A). Path B (f x) y`, with `y : B` in the ambient
/// context and `f : A → B`.
pub(crate) fn fiber_type(
    arena: &mut Arena,
    a_ty: TermId,
    b_ty: TermId,
    f: TermId,
    y: TermId,
) -> Result<TermId, Failure> {
    let a_under = arena.shift(a_ty, 0, 1, 0)?;
    let b_under = arena.shift(b_ty, 0, 1, 0)?;
    let f_under = arena.shift(f, 0, 1, 0)?;
    let x = arena.var(0);
    let b_codomain = arena.shift(b_under, 0, 1, 0)?;
    let f_ty = arena.pi(a_under, b_codomain);
    let annotated = arena.ann(f_under, f_ty);
    let image = arena.app(annotated, x);
    let y_under = arena.shift(y, 0, 1, 0)?;
    let family = arena.shift_dim(b_under, 0, 1, 0)?;
    let path = arena.path(family, image, y_under);
    Ok(arena.sigma(a_ty, path))
}

/// `isContr A = Σ(c : A). Π(y : A). Path A c y`.
pub(crate) fn is_contr_type(arena: &mut Arena, a_ty: TermId) -> Result<TermId, Failure> {
    let a_under = arena.shift(a_ty, 0, 1, 0)?;
    let a_two = arena.shift(a_ty, 0, 2, 0)?;
    let family = arena.shift_dim(a_two, 0, 1, 0)?;
    let chosen = arena.var(1);
    let other = arena.var(0);
    let path = arena.path(family, chosen, other);
    let contracting = arena.pi(a_under, path);
    Ok(arena.sigma(a_ty, contracting))
}

/// `isEquiv f = Π(y : B). isContr (fiber f y)`.
pub(crate) fn is_equiv_type(
    arena: &mut Arena,
    f: TermId,
    a_ty: TermId,
    b_ty: TermId,
) -> Result<TermId, Failure> {
    let a_under = arena.shift(a_ty, 0, 1, 0)?;
    let b_under = arena.shift(b_ty, 0, 1, 0)?;
    let f_under = arena.shift(f, 0, 1, 0)?;
    let y = arena.var(0);
    let fiber = fiber_type(arena, a_under, b_under, f_under, y)?;
    let contractible = is_contr_type(arena, fiber)?;
    Ok(arena.pi(b_ty, contractible))
}

/// `Equiv A B = Σ(f : A → B). isEquiv f`.
pub(crate) fn equiv_type(arena: &mut Arena, a_ty: TermId, b_ty: TermId) -> Result<TermId, Failure> {
    let a_under = arena.shift(a_ty, 0, 1, 0)?;
    let b_under = arena.shift(b_ty, 0, 1, 0)?;
    let b_codomain = arena.shift(b_ty, 0, 1, 0)?;
    let f_ty = arena.pi(a_ty, b_codomain);
    let bound = arena.var(0);
    let is_equiv = is_equiv_type(arena, bound, a_under, b_under)?;
    Ok(arena.sigma(f_ty, is_equiv))
}

/// The type of `fiberPath`:
/// `Π(y : B). Π(xβ0 : fiber f y). Π(xβ1 : fiber f y).
///    Path (fiber f y) xβ0 xβ1`.
pub(crate) fn fiber_path_type(
    arena: &mut Arena,
    a_ty: TermId,
    b_ty: TermId,
    f: TermId,
) -> Result<TermId, Failure> {
    // Under y.
    let a_one = arena.shift(a_ty, 0, 1, 0)?;
    let b_one = arena.shift(b_ty, 0, 1, 0)?;
    let f_one = arena.shift(f, 0, 1, 0)?;
    let y = arena.var(0);
    let fiber = fiber_type(arena, a_one, b_one, f_one, y)?;
    // Under xβ0.
    let fiber_one = arena.shift(fiber, 0, 1, 0)?;
    // Under xβ1.
    let fiber_two = arena.shift(fiber, 0, 2, 0)?;
    let family = arena.shift_dim(fiber_two, 0, 1, 0)?;
    let first = arena.var(1);
    let second = arena.var(0);
    let endpoints = arena.path(family, first, second);
    let over_first = arena.pi(fiber_one, endpoints);
    let over_second = arena.pi(fiber, over_first);
    Ok(arena.pi(b_ty, over_second))
}

/// Beta-reduce a literal lambda applied to a term, without going through an
/// application node (which would need an annotation for the lambda).
pub(crate) fn beta_apply(
    arena: &mut Arena,
    function: TermId,
    argument: TermId,
) -> Result<TermId, Failure> {
    let node = arena.node(function);
    match node.tag {
        crate::arena::Tag::Lam => arena.instantiate_top(node.a, argument, 0),
        _ => Err(crate::arena::internal(
            "KN.meta: beta reduction of a non-lambda",
        )),
    }
}

// ---------------------------------------------------------------------------
// The seven segments of `fiberPath` (CCHM §5, Agda Equiv.agda).
//
// The module context is `[j, k]`: the free dimension `j` at index zero and
// the path dimension `k` at index one. Binders opened here shift both.
// ---------------------------------------------------------------------------

/// `~E = λi. E(~i)`, with its own dimension binder at index zero.
fn negated_family(arena: &mut Arena, line: Line) -> Result<TermId, Failure> {
    let neg = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    arena.subst_dim(line.body, 0, neg, 0)
}

/// The system `sys x i (j=0) = v(~i) y`, `sys x i (j=1) = u(~i) x`, as walls
/// in the context where the composition dimension `i` is at index zero and
/// the module dimension `j` at index one.
fn system_walls(arena: &mut Arena, line: Line, x: TermId, y: TermId) -> Result<TermId, Failure> {
    let face0 = arena.face_eq(1, 0);
    let face1 = arena.face_eq(1, 1);
    let v = v_neg(arena, line, 0, y)?;
    let u = u_neg(arena, line, 0, x)?;
    let empty = arena.walls_empty();
    let rest = arena.wall(face1, u, empty);
    Ok(arena.wall(face0, v, rest))
}

/// `ω0 j = comp^i ~E (sys x) (β(~j))` in the module context `[j, k]`.
fn omega_at(
    arena: &mut Arena,
    line: Line,
    x: TermId,
    beta: TermId,
    y: TermId,
) -> Result<TermId, Failure> {
    let family = negated_family(arena, line)?;
    let base_dim = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    let base = arena.path_app(beta, base_dim);
    let walls = system_walls(arena, line, x, y)?;
    Ok(arena.comp(family, base, walls))
}

/// `θ = fill^i A [k=0 ↦ ω0, k=1 ↦ ω1] (g y)`: a line in `j` from `g y` to
/// `ω`, in the module context `[j, k]`.
fn theta_fill(
    arena: &mut Arena,
    a_ty: TermId,
    g_y: TermId,
    omega0: TermId,
    omega1: TermId,
) -> Result<TermId, Failure> {
    let family = arena.shift_dim(a_ty, 0, 1, 0)?;
    let face0 = arena.face_eq(1, 0);
    let face1 = arena.face_eq(1, 1);
    let empty = arena.walls_empty();
    let rest = arena.wall(face1, omega1, empty);
    let walls = arena.wall(face0, omega0, rest);
    // The base lives in the surrounding context of the fill (fill dimension
    // at index zero), so the module dimension moves up by one.
    let base = arena.shift_dim(g_y, 0, 1, 0)?;
    fill_term(arena, family, base, walls)
}

/// `δ = λj. comp^i E [j=0 ↦ v i y, k=0 ↦ θ0 j (~i), j=1 ↦ u i ω,
///                    k=1 ↦ θ1 j (~i)] (θ j)`, in the module context `[j, k]`.
#[allow(clippy::too_many_arguments)]
fn delta(
    arena: &mut Arena,
    line: Line,
    theta: TermId,
    theta0: TermId,
    theta1: TermId,
    y: TermId,
    omega: TermId,
) -> Result<TermId, Failure> {
    let empty = arena.walls_empty();
    // Under the composition binder: i at 0, j at 1, k at 2.
    let face_j0 = arena.face_eq(1, 0);
    let face_j1 = arena.face_eq(1, 1);
    let face_k0 = arena.face_eq(2, 0);
    let face_k1 = arena.face_eq(2, 1);

    let v = v(arena, line, 0, y)?;
    let neg_i = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    let first = arena.subst_dim(theta0, 0, neg_i, 0)?;
    let last = arena.subst_dim(theta1, 0, neg_i, 0)?;
    // `ω` lives in the body context; under δ's binder `k` moves by two.
    let omega_raised = arena.shift_dim(omega, 0, 2, 0)?;
    let u_omega = u(arena, line, 0, omega_raised)?;

    let mut walls = empty;
    walls = arena.wall(face_k1, last, walls);
    walls = arena.wall(face_k0, first, walls);
    walls = arena.wall(face_j1, u_omega, walls);
    walls = arena.wall(face_j0, v, walls);
    Ok(arena.comp(line.body, theta, walls))
}

/// `fiberPath`, as a closed function term in the ambient context.
///
/// `path` is the path in the universe; `line`, `a`, `b`, `f`, `g` are its
/// derived family, endpoints, forward and inverse maps, all in the ambient
/// context. The returned term is
/// `λ y. λ xβ0. λ xβ1. λ k. (ω, λj. δ(~j))`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fiber_path(
    arena: &mut Arena,
    line: Line,
    a_ty: TermId,
    b_ty: TermId,
    g: TermId,
) -> Result<TermId, Failure> {
    // Under y, xβ0, xβ1: three ordinary binders; under k: one dimension.
    let line_under = Line {
        body: arena.shift(line.body, 0, 3, 0)?,
    };
    let a_plain = arena.shift(a_ty, 0, 3, 0)?;
    let b_plain = arena.shift(b_ty, 0, 3, 0)?;
    let a_body = arena.shift_dim(a_plain, 0, 1, 0)?;
    let b_body = arena.shift_dim(b_plain, 0, 1, 0)?;
    let g_body = arena.shift(g, 0, 3, 0)?;
    let a_codomain = arena.shift(a_body, 0, 1, 0)?;
    let g_ty = arena.pi(b_body, a_codomain);

    let xb0 = arena.var(1);
    let xb1 = arena.var(0);
    let y = arena.var(2);
    let x0 = arena.fst(xb0);
    let b0 = arena.snd(xb0);
    let x1 = arena.fst(xb1);
    let b1 = arena.snd(xb1);

    let g_annotated = arena.ann(g_body, g_ty);
    let g_y = arena.app(g_annotated, y);
    let w0 = omega_at(arena, line_under, x0, b0, y)?;
    let w1 = omega_at(arena, line_under, x1, b1, y)?;

    // ω = hcomp [k=0 ↦ ω0, k=1 ↦ ω1] (g y), over the constant type A.
    let face0 = arena.face_eq(1, 0);
    let face1 = arena.face_eq(1, 1);
    let empty = arena.walls_empty();
    let rest = arena.wall(face1, w1, empty);
    let walls = arena.wall(face0, w0, rest);
    let omega = hcomp(arena, a_body, g_y, walls)?;

    // θ = fill, and the two covers θ0, θ1.
    let theta = theta_fill(arena, a_body, g_y, w0, w1)?;
    let neg = negated_family(arena, line_under)?;
    let neg_j = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    // `fill_term` expects its base in the surrounding context of the fill:
    // the free fill dimension is at index zero there, so the module dimension
    // moves up by one.
    let cover0 = arena.path_app(b0, neg_j);
    let cover0 = arena.shift_dim(cover0, 0, 1, 0)?;
    let walls0 = system_walls(arena, line_under, x0, y)?;
    let theta0 = fill_term(arena, neg, cover0, walls0)?;
    let cover1 = arena.path_app(b1, neg_j);
    let cover1 = arena.shift_dim(cover1, 0, 1, 0)?;
    let walls1 = system_walls(arena, line_under, x1, y)?;
    let theta1 = fill_term(arena, neg, cover1, walls1)?;

    let body = delta(arena, line_under, theta, theta0, theta1, y, omega)?;
    let reversed = {
        let neg = {
            let dim = arena.dvar(0);
            arena.dnot(dim)
        };
        arena.subst_dim(body, 0, neg, 0)?
    };
    let second = arena.path_lam(reversed);
    let pair = arena.pair(omega, second);

    // λk, then λxβ1, λxβ0, λy.
    let term = arena.path_lam(pair);
    let term = arena.lam(term);
    let term = arena.lam(term);
    Ok(arena.lam(term))
}

// ---------------------------------------------------------------------------
// Composition for glueing (CCHM Appendix A, Algorithm 1).
//
//   a       = unglue b                          (on the system psi)
//   a0      = unglue b0
//   Step 1  a1' = comp^i A [psi |-> a] a0
//   Step 2  t1' = comp^i T [psi |-> b] b0
//   Step 3  omega = pres^i f [psi |-> b] b0
//                 = lambda j. comp^i A [psi or (j=1) |-> f t1'] (f(i0) b0)
//   Step 4  (t1, alpha) = equiv f(i1) [delta |-> (t1', sym omega),
//                                       psi   |-> (b(i1), j |-> a1')] a1'
//   Step 5  a1 = comp^j A(i1) [phi(i1) |-> sym alpha j, psi |-> a(i1)] a1'
//   b1      = glue [phi(i1) |-> t1] a1
//
// All terms live in the ambient context Delta; the family and the wall bodies
// live in Delta, i (the composition dimension at index zero). A fresh binder
// inserted in front of a term of Delta shifts every dimension index by one
// (`weaken`); one inserted in front of a term of Delta, i keeps that term's
// own binder at index zero and shifts only the ambient indices
// (`weaken_ambient`).
// ---------------------------------------------------------------------------

/// How to project a glue element to its base type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Projection {
    /// The glue face is the whole cube: apply the forward map.
    Forward,
    /// The glue face is empty: the element is already a base element.
    Identity,
    /// A proper partial face: leave the projection stuck.
    Unglue,
}

pub(crate) struct GlueCompInput {
    /// The `Glue` family term, with the composition dimension at index zero.
    pub(crate) family: TermId,
    /// The composition base, in the ambient context.
    pub(crate) base: TermId,
    /// Wall faces and bodies, both with the composition dimension at index
    /// zero.
    pub(crate) walls: Vec<(TermId, TermId)>,
    /// The wall faces, evaluated in the ambient context.
    pub(crate) wall_faces: Vec<crate::face::Face>,
    /// The glue face in the ambient context.
    pub(crate) glue_face: crate::face::Face,
    /// The glue face at the composition start; absent when its face is empty.
    pub(crate) glue_face_at_zero: Option<crate::face::Face>,
    /// `forall i. phi` as a term in the ambient context, when not empty.
    pub(crate) delta: Option<TermId>,
}

/// How to project an element of a glue type into its base type, decided by the
/// face on which the element is used.
///
/// On `phi` the glue type is the partial type, so `unglue b = f b`; off `phi`
/// the type is the base type and the element is already a base element. Where
/// `phi` intersects the face non-trivially, `unglue` is the only sound choice.
fn projection_on(face: &crate::face::Face, glue_face: &crate::face::Face) -> Projection {
    if glue_face.is_bottom() {
        return Projection::Identity;
    }
    if glue_face.is_top() {
        return Projection::Forward;
    }
    if face.is_bottom() {
        return Projection::Identity;
    }
    if face.disjoint(glue_face) {
        return Projection::Identity;
    }
    let mut solver = crate::face::Solver::new(1_000_000);
    if let Ok(true) = solver.implies(face, glue_face) {
        return Projection::Forward;
    }
    Projection::Unglue
}

fn project(arena: &mut Arena, how: Projection, element: TermId, forward: TermId) -> TermId {
    match how {
        Projection::Forward => arena.app(forward, element),
        Projection::Identity => element,
        Projection::Unglue => arena.unglue(element),
    }
}

/// Build the composite of a glue family (CCHM Algorithm 1).
pub(crate) fn glue_composition(
    arena: &mut Arena,
    input: &GlueCompInput,
) -> Result<TermId, Failure> {
    let node = arena.node(input.family);
    if node.tag != crate::arena::Tag::Glue {
        return Err(crate::arena::internal(
            "KN.meta: glue composition of a non-glue family",
        ));
    }
    let face_t = node.a;
    let ty_t = node.b;
    let base_ty_t = node.c;
    let equiv_t = node.d;
    let fwd_t = arena.fst(equiv_t);
    let zero = arena.d0();
    let one = arena.d1();

    let at0 = |arena: &mut Arena, t: TermId| arena.subst_dim(t, 0, zero, 0);
    let at1 = |arena: &mut Arena, t: TermId| arena.subst_dim(t, 0, one, 0);
    let weaken = |arena: &mut Arena, t: TermId| arena.shift_dim(t, 0, 1, 0);
    let weaken_ambient = |arena: &mut Arena, t: TermId| arena.shift_dim(t, 1, 1, 0);
    let weaken_two = |arena: &mut Arena, t: TermId| arena.shift_dim(t, 0, 2, 0);
    let walls_empty = arena.walls_empty();

    // Step 1: a1' = comp^i A [psi |-> a] (unglue b0).
    let fwd_at_zero = at0(arena, fwd_t)?;
    let base_forward = arena.app(fwd_at_zero, input.base);
    // At the composition start the type is `Glue [phi(i0)] A(i0)`: the base is
    // a partial-type element when `phi(i0)` is everything, and a base-type
    // element when it is empty.
    let base_projection = match &input.glue_face_at_zero {
        None => Projection::Identity,
        Some(face) if face.is_top() => Projection::Forward,
        Some(_) => Projection::Unglue,
    };
    let a0 = match base_projection {
        Projection::Forward => base_forward,
        Projection::Identity => input.base,
        Projection::Unglue => arena.unglue(input.base),
    };
    let mut projected_walls: Vec<(TermId, TermId)> = Vec::new();
    for ((face, body), wall_face) in input.walls.iter().zip(input.wall_faces.iter()) {
        let how = projection_on(wall_face, &input.glue_face);
        let projected = match how {
            Projection::Forward => arena.app(fwd_t, *body),
            Projection::Identity => *body,
            Projection::Unglue => arena.unglue(*body),
        };
        projected_walls.push((*face, projected));
    }
    let mut walls_a1 = walls_empty;
    for (face, body) in projected_walls.iter().rev() {
        walls_a1 = arena.wall(*face, *body, walls_a1);
    }
    let a1p = arena.comp(base_ty_t, a0, walls_a1);

    // Step 2: t1' = comp^i T [psi |-> b] b0.
    let mut walls_t1 = walls_empty;
    for (face, body) in input.walls.iter().rev() {
        walls_t1 = arena.wall(*face, *body, walls_t1);
    }
    let t1p = arena.comp(ty_t, input.base, walls_t1);

    // Step 3: omega = lambda j. comp^i A [psi or (j=1) |-> f t1'] (f(i0) b0).
    // Inside the composition j is at index 1 and the composition dimension at
    // zero; the base lives in Delta, j.
    // The base of `pres` is the same projected base as Step 1: `a0 = unglue b0`.
    let base_omega = weaken(arena, a0)?;
    let fwd_under = weaken_ambient(arena, fwd_t)?;
    let t1p_under = weaken_two(arena, t1p)?;
    let omega_wall_value = arena.app(fwd_under, t1p_under);
    let mut walls_omega = arena.walls_empty();
    // The union face psi or (j=1) is covered by the single wall f t1': on psi
    // the element b has composite t1', and f t1' is exactly f b there.
    let face_j1 = arena.face_eq(1, 1);
    walls_omega = arena.wall(face_j1, omega_wall_value, walls_omega);
    for (face, _body) in input.walls.iter().rev() {
        let face_under = arena.shift_dim(*face, 0, 1, 0)?;
        walls_omega = arena.wall(face_under, omega_wall_value, walls_omega);
    }
    let family_omega = weaken_ambient(arena, base_ty_t)?;
    let omega_body = arena.comp(family_omega, base_omega, walls_omega);
    let omega = arena.path_lam(omega_body);

    // Step 4: (t1, alpha) = equiv f(i1) [delta |-> (t1', sym omega),
    //                                     psi   |-> (b(i1), j |-> a1')] a1'.
    let ty_one = at1(arena, ty_t)?;
    let base_ty_one = at1(arena, base_ty_t)?;
    let equiv_one = at1(arena, equiv_t)?;
    let fwd_one = at1(arena, fwd_t)?;
    let ie_one = arena.snd(equiv_one);
    let fiber = fiber_type(arena, ty_one, base_ty_one, fwd_one, a1p)?;
    let proof = arena.app(ie_one, a1p);
    let center = arena.fst(proof);
    let contract = arena.snd(proof);
    let contract_under = weaken(arena, contract)?;

    let mut walls_equiv = arena.walls_empty();
    // The psi branches: (b(i1), lambda j. a1').
    let constant_path = {
        let inner = weaken(arena, a1p)?;
        arena.path_lam(inner)
    };
    for (face, body) in input.walls.iter().rev() {
        let b_at_one = at1(arena, *body)?;
        let element = arena.pair(b_at_one, constant_path);
        let face_one = at1(arena, *face)?;
        let face_under = weaken(arena, face_one)?;
        let element_under = weaken(arena, element)?;
        let applied = arena.app(contract_under, element_under);
        let comp_dim = arena.dvar(0);
        let wall_term = arena.path_app(applied, comp_dim);
        walls_equiv = arena.wall(face_under, wall_term, walls_equiv);
    }
    // The delta branch: (t1', sym omega).
    if let Some(delta) = input.delta {
        let delta_under = weaken(arena, delta)?;
        let omega_inv = path_inverse(arena, omega)?;
        let element = arena.pair(t1p, omega_inv);
        let element_under = weaken(arena, element)?;
        let applied = arena.app(contract_under, element_under);
        let comp_dim = arena.dvar(0);
        let wall_term = arena.path_app(applied, comp_dim);
        walls_equiv = arena.wall(delta_under, wall_term, walls_equiv);
    }
    let fiber_under = weaken(arena, fiber)?;
    let center_under = weaken(arena, center)?;
    let contr = arena.comp(fiber_under, center_under, walls_equiv);
    let t1 = arena.fst(contr);
    let alpha = arena.snd(contr);

    // Step 5: a1 = comp^j A(i1) [phi(i1) |-> sym alpha j, psi |-> a(i1)] a1'.
    // `alpha` runs from f t1 to a1'; the wall has to start at a1' at j = 0.
    let alpha_inv = path_inverse(arena, alpha)?;
    let alpha_under = weaken(arena, alpha_inv)?;
    let mut walls_final = arena.walls_empty();
    for (face, body) in projected_walls.iter().rev() {
        let face_one = at1(arena, *face)?;
        let face_under = weaken(arena, face_one)?;
        let body_one = at1(arena, *body)?;
        let body_under = weaken(arena, body_one)?;
        walls_final = arena.wall(face_under, body_under, walls_final);
    }
    {
        let face_one = at1(arena, face_t)?;
        let face_under = weaken(arena, face_one)?;
        let comp_dim = arena.dvar(0);
        let wall_term = arena.path_app(alpha_under, comp_dim);
        walls_final = arena.wall(face_under, wall_term, walls_final);
    }
    let base_ty_under = weaken(arena, base_ty_one)?;
    let composite = arena.comp(base_ty_under, a1p, walls_final);

    // b1 = glue [phi(i1) |-> t1] a1.
    let face_one = at1(arena, face_t)?;
    Ok(arena.glue_elem(face_one, t1, composite))
}

/// `sym p = λi. p(~i)`, as a term. The path is either a literal path
/// abstraction or a neutral path.
pub(crate) fn path_inverse(arena: &mut Arena, path: TermId) -> Result<TermId, Failure> {
    let node = arena.node(path);
    let tag = node.tag;
    let body = node.a;
    let neg = {
        let dim = arena.dvar(0);
        arena.dnot(dim)
    };
    match tag {
        crate::arena::Tag::PathLam => {
            let body = arena.subst_dim(body, 0, neg, 0)?;
            Ok(arena.path_lam(body))
        }
        _ => {
            let applied = arena.path_app(path, neg);
            Ok(arena.path_lam(applied))
        }
    }
}

/// `pathToEquiv : (P : Path U A B) → Equiv A B`.
///
/// `pathToEquiv P = (transp P, λ y. ((g y, sym (γ y)), fiberPath y))`, in the
/// ambient context where `path` is bound.
pub(crate) fn path_to_equiv(
    arena: &mut Arena,
    line: Line,
    a_ty: TermId,
    b_ty: TermId,
) -> Result<TermId, Failure> {
    let pair = path_to_equis_equiv(arena, line, a_ty, b_ty)?;
    Ok(arena.lam(pair))
}

/// The body of `pathToEquiv`: the pair `(transp P, pathToisEquiv)` in the
/// ambient context, without the wrapper over the path term.
pub(crate) fn path_to_equis_equiv(
    arena: &mut Arena,
    line: Line,
    a_ty: TermId,
    b_ty: TermId,
) -> Result<TermId, Failure> {
    let forward = forward_map(arena, line)?;
    let inverse = inverse_map(arena, line)?;
    // A Π codomain lives under the generated binder.
    let a_codomain = arena.shift(a_ty, 0, 1, 0)?;
    let inverse_ty = arena.pi(b_ty, a_codomain);
    let gamma_t = gamma(arena, line, forward, inverse, inverse_ty)?;
    let fiber_path_t = fiber_path(arena, line, a_ty, b_ty, inverse)?;

    // Under the binder `y : B`.
    let y = arena.var(0);
    let inverse_under = arena.shift(inverse, 0, 1, 0)?;
    let gamma_under = arena.shift(gamma_t, 0, 1, 0)?;
    let g_y = beta_apply(arena, inverse_under, y)?;
    let gamma_y = beta_apply(arena, gamma_under, y)?;
    let symmetric = path_inverse(arena, gamma_y)?;
    // The center is substituted for `xβ0` inside `fiberPath`, where it is
    // projected: annotate it so the projections can synthesise its type.
    let a_under = arena.shift(a_ty, 0, 1, 0)?;
    let b_under = arena.shift(b_ty, 0, 1, 0)?;
    let f_under = arena.shift(forward, 0, 1, 0)?;
    let center_ty = fiber_type(arena, a_under, b_under, f_under, y)?;
    let center = arena.pair(g_y, symmetric);
    let center = arena.ann(center, center_ty);

    // In `[P, y, xβ1]`: `fiberPath y center x`.
    let fiber_path_under = arena.shift(fiber_path_t, 0, 1, 0)?;
    let fiber_path_y = beta_apply(arena, fiber_path_under, y)?;
    let fiber_path_y = arena.shift(fiber_path_y, 0, 1, 0)?;
    let center_under = arena.shift(center, 0, 1, 0)?;
    let x = arena.var(0);
    let step = beta_apply(arena, fiber_path_y, center_under)?;
    let body = beta_apply(arena, step, x)?;
    let contract = arena.lam(body);

    let proof = arena.pair(center, contract);
    let proof = arena.lam(proof);
    Ok(arena.pair(forward, proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::Checker;
    use crate::core::{Budget, Limits};
    use crate::face::Dim;
    use crate::value::{Evaluator, Head, Neutral, Spine, Val, neutral};

    use std::rc::Rc;

    fn path_setup(arena: &mut Arena) -> (TermId, TermId) {
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        (u0, bool_ty)
    }

    #[test]
    fn forward_map_has_the_transport_type() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let f = forward_map(&mut arena, line).expect("f");
        // Type: Π(P). Π(x : A). B, with the binder x under P.
        let b_cod = arena.shift(b_ty, 0, 1, 0).unwrap();
        let inner = arena.pi(a_ty, b_cod);
        let ty = arena.pi(path_ty, inner);
        let term = arena.lam(f);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(ty, term).expect("forward map type");
    }

    #[test]
    fn open_forward_map_applies() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let f = forward_map(&mut arena, line).expect("f");
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        // Under [P, x].
        let f_one = arena.shift(f, 0, 1, 0).unwrap();
        let a_one = arena.shift(a_ty, 0, 1, 0).unwrap();
        let b_one = arena.shift(b_ty, 0, 1, 0).unwrap();
        let b_cod = arena.shift(b_one, 0, 1, 0).unwrap();
        let f_ty = arena.pi(a_one, b_cod);
        let annotated = arena.ann(f_one, f_ty);
        let x = arena.var(0);
        let applied = arena.app(annotated, x);
        let ty = arena.pi(a_ty, b_one);
        let full = arena.pi(path_ty, ty);
        let body = arena.lam(applied);
        let term = arena.lam(body);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker
            .check_decl(full, term)
            .expect("forward map with open family");
    }

    #[test]
    fn open_fiber_pieces() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let family = arena.dvar(0);
        let a_ty = arena.path_app(p, zero);
        let _ = family;
        let a_one = arena.shift(a_ty, 0, 1, 0).unwrap();
        let ty = arena.pi(bool_ty, a_one);
        let full = arena.pi(path_ty, ty);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_opaque(full).expect("open A type");
    }

    #[test]
    fn fiber_type_closed() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let id = arena.var(0);
        let f = arena.lam(id);
        let y = arena.true_();
        let fib = fiber_type(&mut arena, bool_ty, bool_ty, f, y).expect("fiber");
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_opaque(fib).expect("closed fiber type");
    }

    #[test]
    fn fiber_type_is_well_formed() {
        let mut arena = Arena::new();
        let (u0, bool_ty) = path_setup(&mut arena);
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let f = forward_map(&mut arena, line).expect("f");
        let a_one = arena.shift(a_ty, 0, 1, 0).unwrap();
        let b_one = arena.shift(b_ty, 0, 1, 0).unwrap();
        let f_one = arena.shift(f, 0, 1, 0).unwrap();
        let y = arena.var(0);
        let fib = fiber_type(&mut arena, a_one, b_one, f_one, y).expect("fiber");
        let ty = arena.pi(b_ty, fib);
        let full = arena.pi(path_ty, ty);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_opaque(full).expect("fiber type");
    }

    #[test]
    fn fiber_path_type_is_well_formed() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let f = forward_map(&mut arena, line).expect("f");
        let ty = fiber_path_type(&mut arena, a_ty, b_ty, f).expect("type");
        let full_ty = arena.pi(path_ty, ty);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_opaque(full_ty).expect("fiberPath type");
    }

    #[test]
    fn fiber_path_is_well_typed() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        // P : Path U0 Bool Bool.
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        // Under λP.
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let f = forward_map(&mut arena, line).expect("f");
        let g = inverse_map(&mut arena, line).expect("g");
        let ty = fiber_path_type(&mut arena, a_ty, b_ty, f).expect("type");
        let term = fiber_path(&mut arena, line, a_ty, b_ty, g).expect("term");
        let full_ty = arena.pi(path_ty, ty);
        let full = arena.lam(term);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(full_ty, full).expect("fiberPath checks");
    }

    #[test]
    fn gamma_is_well_typed_for_an_open_line() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let f = forward_map(&mut arena, line).expect("f");
        let g = inverse_map(&mut arena, line).expect("g");
        let a_codomain = arena.shift(a_ty, 0, 1, 0).unwrap();
        let g_ty = arena.pi(b_ty, a_codomain);
        // Under [P, y].
        let a_one = arena.shift(a_ty, 0, 1, 0).unwrap();
        let b_one = arena.shift(b_ty, 0, 1, 0).unwrap();
        let f_one = arena.shift(f, 0, 1, 0).unwrap();
        let g_one = arena.shift(g, 0, 1, 0).unwrap();
        let y = arena.var(0);
        let f_ty_one = {
            let b_cod = arena.shift(b_one, 0, 1, 0).unwrap();
            arena.pi(a_one, b_cod)
        };
        let g_ty_one = {
            let a_cod = arena.shift(a_one, 0, 1, 0).unwrap();
            arena.pi(b_one, a_cod)
        };
        let g_annotated = arena.ann(g_one, g_ty_one);
        let g_y = arena.app(g_annotated, y);
        let b_cod = arena.shift(b_one, 0, 1, 0).unwrap();
        let f_ty = arena.pi(a_one, b_cod);
        let _ = f_ty_one;
        let f_annotated = arena.ann(f_one, f_ty);
        let f_g_y = arena.app(f_annotated, g_y);
        let family_path = arena.shift_dim(b_one, 0, 1, 0).unwrap();
        let ty = arena.path(family_path, y, f_g_y);
        let gamma_t = gamma(&mut arena, line, f, g, g_ty).expect("gamma");
        let term = arena.lam(gamma_t);
        let inner_ty = arena.pi(b_ty, ty);
        let full_ty = arena.pi(path_ty, inner_ty);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_opaque(full_ty).expect("gamma type");
        checker.check_decl(full_ty, term).expect("gamma checks");
    }

    /// The four-field equivalence between two types.
    fn four_field_type(arena: &mut Arena, ty: TermId, base: TermId) -> TermId {
        let base_under = arena.shift(base, 0, 1, 0).unwrap();
        let f_ty = arena.pi(ty, base_under);
        let base_one = arena.shift(base, 0, 1, 0).unwrap();
        let ty_two = arena.shift(ty, 0, 2, 0).unwrap();
        let g_ty = arena.pi(base_one, ty_two);
        let t_var = arena.var(0);
        let g_var = arena.var(1);
        let f_var = arena.var(2);
        let f_applied = arena.app(f_var, t_var);
        let eta_left = arena.app(g_var, f_applied);
        let ty_three = arena.shift(ty, 0, 3, 0).unwrap();
        let eta_family = arena.shift_dim(ty_three, 0, 1, 0).unwrap();
        let eta_path = arena.path(eta_family, eta_left, t_var);
        let eta_ty = arena.pi(ty_two, eta_path);
        let base_three = arena.shift(base, 0, 3, 0).unwrap();
        let eps_family = arena.shift_dim(base_three, 0, 1, 0).unwrap();
        let f_three = arena.var(3);
        let g_two = arena.var(2);
        let a_var = arena.var(0);
        let g_applied = arena.app(g_two, a_var);
        let eps_left = arena.app(f_three, g_applied);
        let eps_path = arena.path(eps_family, eps_left, a_var);
        let eps_ty = arena.pi(base_three, eps_path);
        let inner = arena.sigma(eta_ty, eps_ty);
        let inner = arena.sigma(g_ty, inner);
        arena.sigma(f_ty, inner)
    }

    /// `not` with its two `twice` homotopies, as a four-field equivalence.
    fn not_equivalence(arena: &mut Arena) -> TermId {
        let bool_ty = arena.bool_ty();
        let motive = arena.lam(bool_ty);
        let true_ = arena.true_();
        let false_ = arena.false_();
        let b = arena.var(0);
        let not = {
            let body = arena.bool_elim(motive, false_, true_, b);
            arena.lam(body)
        };
        let path_motive = {
            let bool_dim = arena.shift_dim(bool_ty, 0, 1, 0).unwrap();
            let x = arena.var(0);
            let not_x = arena.app(not, x);
            let not_not_x = arena.app(not, not_x);
            let path = arena.path(bool_dim, not_not_x, x);
            arena.lam(path)
        };
        let yes = arena.path_lam(true_);
        let no = arena.path_lam(false_);
        let b2 = arena.var(0);
        let twice = {
            let body = arena.bool_elim(path_motive, yes, no, b2);
            arena.lam(body)
        };
        let tail = arena.pair(twice, twice);
        let tail = arena.pair(not, tail);
        arena.pair(not, tail)
    }

    #[test]
    fn path_to_equiv_transports_along_ua_not() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let record = not_equivalence(&mut arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let ua_body = arena.glue_type(face, bool_ty, bool_ty, record);
        let ua = arena.path_lam(ua_body);
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(ua, family),
        };
        let zero = arena.d0();
        let one = arena.d1();
        let a_ty = arena.path_app(ua, zero);
        let b_ty = arena.path_app(ua, one);
        let pte = path_to_equiv(&mut arena, line, a_ty, b_ty).expect("pathToEquiv");
        let specialised = beta_apply(&mut arena, pte, ua).expect("specialise");
        let forward = arena.fst(specialised);
        let truth = arena.true_();
        let term = arena.app(forward, truth);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let value = evaluator.eval(term, &None, 0).expect("eval");
        let quoted = evaluator
            .quote(crate::value::Levels::new(0, 0), &value, 0)
            .expect("quote");
        let printed = crate::print::pretty(evaluator.arena, quoted);
        assert_eq!(printed, "false");
    }

    #[test]
    fn paper_equivalence_glue_transports() {
        // `ua` of the four-field `not` record is a path; `pathToEquiv` turns
        // it into a paper equivalence, which then forms the glue of a second
        // `ua`. Transport along the second `ua` must compute through the
        // `isEquiv` component.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let record = not_equivalence(&mut arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let ua_body = arena.glue_type(face, bool_ty, bool_ty, record);
        let ua = arena.path_lam(ua_body);
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(ua, family),
        };
        let zero = arena.d0();
        let one = arena.d1();
        let a_ty = arena.path_app(ua, zero);
        let b_ty = arena.path_app(ua, one);
        let pte = path_to_equiv(&mut arena, line, a_ty, b_ty).expect("pathToEquiv");
        let paper_equiv = beta_apply(&mut arena, pte, ua).expect("paper equivalence");
        let face2 = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let ua2_body = arena.glue_type(face2, bool_ty, bool_ty, paper_equiv);
        let ua2 = arena.path_lam(ua2_body);
        let tdim = arena.dvar(0);
        let transport_line = Line {
            body: arena.path_app(ua2, tdim),
        };
        let truth = arena.true_();
        let empty = arena.walls_empty();
        let term = arena.comp(transport_line.body, truth, empty);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let value = evaluator.eval(term, &None, 0).expect("eval");
        let quoted = evaluator
            .quote(crate::value::Levels::new(0, 0), &value, 0)
            .expect("quote");
        let printed = crate::print::pretty(evaluator.arena, quoted);
        assert_eq!(printed, "false");
    }

    /// A paper equivalence of `Bool` with forward map `not`, obtained from
    /// `pathToEquiv` of the four-field `ua`.
    fn paper_not_equivalence(arena: &mut Arena) -> TermId {
        let bool_ty = arena.bool_ty();
        let record = not_equivalence(arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let ua_body = arena.glue_type(face, bool_ty, bool_ty, record);
        let ua = arena.path_lam(ua_body);
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(ua, family),
        };
        let zero = arena.d0();
        let one = arena.d1();
        let a_ty = arena.path_app(ua, zero);
        let b_ty = arena.path_app(ua, one);
        let pte = path_to_equiv(arena, line, a_ty, b_ty).expect("pathToEquiv");
        beta_apply(arena, pte, ua).expect("paper equivalence")
    }

    fn transport_value(arena: &mut Arena, term: TermId) -> String {
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(arena, &[], &mut budget);
        let value = evaluator.eval(term, &None, 0).expect("eval");
        let quoted = evaluator
            .quote(crate::value::Levels::new(0, 0), &value, 0)
            .expect("quote");
        crate::print::pretty(evaluator.arena, quoted)
    }

    #[test]
    fn glue_composition_reverses_ua() {
        // `Glue [(i = 1) |-> (Bool, e)] Bool` transports through the inverse
        // of the equivalence: `true` becomes `not true = false`.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let paper = paper_not_equivalence(&mut arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, true, 0).expect("face")
        };
        let body = arena.glue_type(face, bool_ty, bool_ty, paper);
        let ua = arena.path_lam(body);
        let tdim = arena.dvar(0);
        let family = arena.path_app(ua, tdim);
        let truth = arena.true_();
        let empty = arena.walls_empty();
        let term = arena.comp(family, truth, empty);
        assert_eq!(transport_value(&mut arena, term), "false");
    }

    #[test]
    fn glue_composition_with_a_total_face_is_the_system() {
        // The glue face is the whole cube: the type is the partial type
        // `Bool`, and the composite is an ordinary composition in `Bool`.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let paper = paper_not_equivalence(&mut arena);
        let total_face = arena.face_top();
        let family = arena.glue_type(total_face, bool_ty, bool_ty, paper);
        let truth = arena.true_();
        let empty = arena.walls_empty();
        let term = arena.comp(family, truth, empty);
        assert_eq!(transport_value(&mut arena, term), "true");
    }

    #[test]
    fn glue_composition_with_a_wall_on_the_glue_face() {
        // The wall sits on the glue face itself, where the type is the partial
        // type `Bool`, so the wall value is a plain `Bool` element and it is
        // mapped forward into the base. The composite is computable.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let paper = paper_not_equivalence(&mut arena);
        let family = {
            let j = arena.dvar(0);
            let face = arena.face_eq_term(j, false, 0).expect("face");
            arena.glue_type(face, bool_ty, bool_ty, paper)
        };
        let base = arena.true_();
        let wall_face = {
            let j = arena.dvar(0);
            arena.face_eq_term(j, false, 0).expect("face")
        };
        let wall_body = arena.false_();
        let empty = arena.walls_empty();
        let walls = arena.wall(wall_face, wall_body, empty);
        let comp = arena.comp(family, base, walls);
        let term = arena.path_lam(comp);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let family_value = evaluator.eval(term, &None, 0).expect("eval");
        let body = match &*family_value {
            crate::value::Val::PathLam(closure) => evaluator
                .eval_closure_dim(closure, crate::face::Dim::zero(), 0)
                .expect("apply"),
            _ => panic!("a path was expected"),
        };
        let glue_elem = matches!(&*body, crate::value::Val::GlueElem { .. });
        assert!(
            glue_elem,
            "the composite is a glue element on the glue face"
        );
    }

    #[test]
    fn glue_composition_with_the_face_at_the_start() {
        // The glue face is `(i = 0)`: at the start the type is the partial
        // type `T = Bool` glued by `e`, while at the end it is the base type
        // `Bool`. Transporting `true` through the gluing applies the forward
        // map, so the composite is `not true = false`.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let paper = paper_not_equivalence(&mut arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let family = arena.glue_type(face, bool_ty, bool_ty, paper);
        let truth = arena.true_();
        let empty = arena.walls_empty();
        let term = arena.comp(family, truth, empty);
        assert_eq!(transport_value(&mut arena, term), "false");
    }

    #[test]
    fn universe_composition_with_a_wall_is_the_glue_type() {
        // The rule of CCHM §7.1:
        //
        //   comp^j U [(i = 1) |-> ua j] Bool
        //     = Glue [(i = 1) |-> (Bool, pathToEquiv (lambda j. ua (1-j)))] Bool
        //
        // `pathToEquiv` of the reversed `ua not` is `not` again, so the
        // forward map of the resulting glue is `not`.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let record = not_equivalence(&mut arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let ua_body = arena.glue_type(face, bool_ty, bool_ty, record);
        let ua = arena.path_lam(ua_body);
        // Inside the path binder the ambient variable is at index 0; inside
        // the composition binder it is at index 1.
        let wall_face = {
            let ambient = arena.dvar(1);
            arena.face_eq_term(ambient, true, 0).expect("face")
        };
        let wall_body = {
            let comp_dim = arena.dvar(0);
            arena.path_app(ua, comp_dim)
        };
        let empty = arena.walls_empty();
        let walls = arena.wall(wall_face, wall_body, empty);
        let family = arena.univ(0);
        let composite = arena.comp(family, bool_ty, walls);
        let term = arena.path_lam(composite);

        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let family_value = evaluator.eval(term, &None, 0).expect("eval");
        let glue = match &*family_value {
            crate::value::Val::PathLam(closure) => evaluator
                .eval_closure_dim(closure, crate::face::Dim::one(), 0)
                .expect("apply at one"),
            _ => panic!("a path was expected"),
        };
        let (fwd, ty) = match &*glue {
            crate::value::Val::Glue { fwd, ty, .. } => (fwd.clone(), ty.clone()),
            _ => panic!("a glue type was expected"),
        };
        assert!(matches!(&*ty, crate::value::Val::Bool));
        let truth = Rc::new(crate::value::Val::True);
        let image = evaluator.apply(&fwd, truth, 0).expect("forward map");
        assert!(matches!(&*image, crate::value::Val::False));
    }

    #[test]
    fn ua_beta_and_equiv_proof_compute() {
        // `ua beta`: the forward map of `pathToEquiv (ua e)` is `e.1` on
        // points.  `equiv-proof` at `y` returns the centre of the fibre of
        // `e.1` over `y`, whose `A`-component is the inverse image `g y`.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let record = not_equivalence(&mut arena);
        let face = {
            let dim = arena.dvar(0);
            arena.face_eq_term(dim, false, 0).expect("face")
        };
        let ua_body = arena.glue_type(face, bool_ty, bool_ty, record);
        let ua = arena.path_lam(ua_body);
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(ua, family),
        };
        let zero = arena.d0();
        let one = arena.d1();
        let a_ty = arena.path_app(ua, zero);
        let b_ty = arena.path_app(ua, one);
        let pte = path_to_equiv(&mut arena, line, a_ty, b_ty).expect("pathToEquiv");
        let specialised = beta_apply(&mut arena, pte, ua).expect("specialise");

        // `snd specialised : isEquiv (fst specialised)`.  Apply it at `false`.
        let is_equiv = arena.snd(specialised);
        let ffalse = arena.false_();
        let proof = arena.app(is_equiv, ffalse);
        let centre = arena.fst(proof);
        let preimage = arena.fst(centre);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let value = evaluator.eval(preimage, &None, 0).expect("eval");
        let quoted = evaluator
            .quote(crate::value::Levels::new(0, 0), &value, 0)
            .expect("quote");
        // `not true = false`, so `not false = true`.
        assert_eq!(crate::print::pretty(evaluator.arena, quoted), "true");
    }

    #[test]
    fn fiber_center_is_well_typed() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let f = forward_map(&mut arena, line).expect("f");
        let g = inverse_map(&mut arena, line).expect("g");
        let a_codomain = arena.shift(a_ty, 0, 1, 0).unwrap();
        let g_ty = arena.pi(b_ty, a_codomain);
        let gamma_t = gamma(&mut arena, line, f, g, g_ty).expect("gamma");
        // Under [P, y].
        let a_one = arena.shift(a_ty, 0, 1, 0).unwrap();
        let b_one = arena.shift(b_ty, 0, 1, 0).unwrap();
        let f_one = arena.shift(f, 0, 1, 0).unwrap();
        let g_one = arena.shift(g, 0, 1, 0).unwrap();
        let gamma_one = arena.shift(gamma_t, 0, 1, 0).unwrap();
        let y = arena.var(0);
        let a_cod = arena.shift(a_one, 0, 1, 0).unwrap();
        let g_ty_one = arena.pi(b_one, a_cod);
        let g_annotated = arena.ann(g_one, g_ty_one);
        let g_y = arena.app(g_annotated, y);
        let gamma_y = beta_apply(&mut arena, gamma_one, y).expect("gamma y");
        let sym = path_inverse(&mut arena, gamma_y).expect("sym");
        let center = arena.pair(g_y, sym);
        let fiber = fiber_type(&mut arena, a_one, b_one, f_one, y).expect("fiber");
        let inner_ty = arena.pi(b_ty, fiber);
        let full_ty = arena.pi(path_ty, inner_ty);
        let body = arena.lam(center);
        let term = arena.lam(body);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(full_ty, term).expect("center checks");
    }

    #[test]
    fn path_to_equiv_is_well_typed() {
        let mut arena = Arena::new();
        let u0 = arena.univ(0);
        let bool_ty = arena.bool_ty();
        let path_ty = arena.path(u0, bool_ty, bool_ty);
        let p = arena.var(0);
        let zero = arena.d0();
        let one = arena.d1();
        let family = arena.dvar(0);
        let line = Line {
            body: arena.path_app(p, family),
        };
        let a_ty = arena.path_app(p, zero);
        let b_ty = arena.path_app(p, one);
        let ty = equiv_type(&mut arena, a_ty, b_ty).expect("equivalence type");
        let term = path_to_equiv(&mut arena, line, a_ty, b_ty).expect("pathToEquiv");
        let full_ty = arena.pi(path_ty, ty);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker
            .check_decl(full_ty, term)
            .expect("pathToEquiv checks");
    }

    #[test]
    fn omega0_left_endpoint_is_the_path_point() {
        // In the module context `[j, k]`, `ω0` at `j = 0` is `y`.
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let line = Line { body: bool_ty };
        let x0 = arena.var(1);
        let beta = arena.var(0);
        let y = arena.var(2);
        let w0 = omega0(&mut arena, line, x0, beta, y).expect("omega0");
        // Index zero is the nearest variable: beta0, x0, y.
        let env_ord = crate::value::env_cons_ord(
            Rc::new(Val::Ne(Neutral {
                head: Head::Var(0),
                spine: vec![Spine::PathApp {
                    dim: Dim::zero(),
                    ty: None,
                }],
                ty: None,
            })),
            &crate::value::env_cons_ord(neutral(1), &crate::value::env_cons_ord(neutral(2), &None)),
        );
        let env = crate::value::env_cons_dim(Dim::zero(), &env_ord);
        let mut budget = Budget::new(&Limits::default());
        let printed;
        {
            let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
            let value = evaluator.eval(w0, &env, 0).expect("eval");
            let quoted = evaluator
                .quote(crate::value::Levels::new(3, 1), &value, 0)
                .expect("quote");
            printed = crate::print::pretty(evaluator.arena, quoted);
        }
        assert_eq!(printed, "#0", "omega0 at j = 0 should be y");
    }

    #[test]
    fn v_neg_at_one_is_the_base_for_bool() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let line = Line { body: bool_ty };
        let truth = arena.true_();
        let term = v_neg(&mut arena, line, 0, truth).expect("vneg");
        let one = crate::face::Dim::one();
        let env = crate::value::env_cons_dim(one, &None);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let value = evaluator.eval(term, &env, 0).expect("eval");
        let quoted = evaluator
            .quote(crate::value::Levels::new(0, 1), &value, 0)
            .expect("quote");
        let printed = crate::print::pretty(&arena, quoted);
        assert_eq!(printed, "true", "v(~1) true");
    }

    #[test]
    fn fill_of_a_constant_type_is_the_base() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let true_ = arena.true_();
        let empty = arena.walls_empty();
        let filled = fill_term(&mut arena, bool_ty, true_, empty).expect("fill");
        let term = arena.path_lam(filled);
        let ty = arena.path(bool_ty, true_, true_);
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(ty, term).expect("fill checks");
    }

    #[test]
    fn omega0_is_well_typed_for_a_constant_line() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let f_ty = arena.pi(bool_ty, bool_ty);
        let line = Line { body: bool_ty };
        let forward = forward_map(&mut arena, line).expect("f");

        // Type: (y : Bool) (x0 : Bool) (β0 : f x0 ≡ y) -> y ≡ x0.
        let beta_ty = {
            let x = arena.var(0);
            let annotated = arena.ann(forward, f_ty);
            let fx = arena.app(annotated, x);
            let y = arena.var(1);
            arena.path(bool_ty, fx, y)
        };
        let body_ty = {
            let y = arena.var(2);
            let x = arena.var(1);
            arena.path(bool_ty, y, x)
        };
        let beta_pi = arena.pi(beta_ty, body_ty);
        let x_pi = arena.pi(bool_ty, beta_pi);
        let ty = arena.pi(bool_ty, x_pi);

        // Term: λ y. λ x0. λ β0. plam j. ω0.
        let beta = arena.var(0);
        let x0 = arena.var(1);
        let y = arena.var(2);
        let body = omega0(&mut arena, line, x0, beta, y).expect("omega0");
        let body = arena.path_lam(body);
        let t1 = arena.lam(body);
        let t2 = arena.lam(t1);
        let term = arena.lam(t2);

        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(ty, term).expect("omega0 checks");
    }

    #[test]
    fn omega_is_well_typed_for_a_constant_line() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let a_ty = bool_ty;
        let f_ty = arena.pi(bool_ty, bool_ty);
        let g_ty = arena.pi(bool_ty, bool_ty);
        let line = Line { body: bool_ty };
        let forward = forward_map(&mut arena, line).expect("f");
        let inverse = inverse_map(&mut arena, line).expect("g");

        // Bind y, xβ0, xβ1, k.
        let f_ann = arena.ann(forward, f_ty);
        let g_ann = arena.ann(inverse, g_ty);
        let fiber_ty = {
            // fiber over y: Σ x, f x ≡ y, under y only (y = var0 outside the
            // Σ binder, var1 inside it).
            let y = arena.var(1);
            let x = arena.var(0);
            let fx = arena.app(f_ann, x);
            let path = arena.path(bool_ty, fx, y);
            arena.sigma(bool_ty, path)
        };
        let f_ty2 = f_ty;
        let _ = f_ty2;
        // Types of xβ0 and xβ1 are fiber_ty under y.
        let xb_ty = fiber_ty;

        // Build ω under y,xβ0,xβ1,k.
        let xb0 = arena.var(1);
        let xb1 = arena.var(0);
        let x0 = arena.fst(xb0);
        let b0 = arena.snd(xb0);
        let x1 = arena.fst(xb1);
        let b1 = arena.snd(xb1);
        let y = arena.var(2);
        let g_y = arena.app(g_ann, y);
        let w0 = omega0(&mut arena, line, x0, b0, y).expect("omega0");
        let w1 = omega0(&mut arena, line, x1, b1, y).expect("omega1");
        let k = arena.dvar(1);
        let face0 = arena.face_eq_term(k, false, 0).expect("face");
        let face1 = arena.face_eq_term(k, true, 0).expect("face");
        let empty = arena.walls_empty();
        let rest = arena.wall(face1, w1, empty);
        let walls = arena.wall(face0, w0, rest);
        let omega = hcomp(&mut arena, a_ty, g_y, walls).expect("omega");
        let left = {
            let zero = arena.d0();
            arena.subst_dim(omega, 0, zero, 0).expect("left")
        };
        let right = {
            let one = arena.d1();
            arena.subst_dim(omega, 0, one, 0).expect("right")
        };
        let path_ty = arena.path(a_ty, left, right);
        let term = arena.path_lam(omega);
        let _ = (xb_ty, xb1);

        // λ y. λ xβ0. λ xβ1. plam k. ω
        let body = arena.lam(term);
        let body = arena.lam(body);
        let term = arena.lam(body);
        let ty = {
            // xβ1 lives under xβ0, so its fiber type moves up one binder.
            let xb1_ty = arena.shift(xb_ty, 0, 1, 0).expect("shift");
            let inner = arena.pi(xb1_ty, path_ty);
            let inner = arena.pi(xb_ty, inner);
            arena.pi(bool_ty, inner)
        };
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(ty, term).expect("omega checks");
    }

    #[test]
    fn gamma_is_well_typed_for_a_constant_line() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let domain = bool_ty;
        let codomain = bool_ty;
        let g_ty = arena.pi(domain, codomain);
        let f_ty = arena.pi(domain, codomain);
        let line = Line { body: bool_ty };
        let forward = forward_map(&mut arena, line).expect("f");
        let inverse = inverse_map(&mut arena, line).expect("g");

        let y = arena.var(0);
        let annotated = arena.ann(inverse, g_ty);
        let gy = arena.app(annotated, y);
        let annotated_f = arena.ann(forward, f_ty);
        let fgy = arena.app(annotated_f, gy);
        let family = bool_ty;
        let path_ty = arena.path(family, y, fgy);
        let ty = arena.pi(bool_ty, path_ty);
        let term = gamma(&mut arena, line, forward, inverse, g_ty).expect("gamma");
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let mut checker = Checker::new(&mut evaluator);
        checker.check_decl(ty, term).expect("gamma checks");
    }
}
