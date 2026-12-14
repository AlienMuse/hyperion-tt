//! Directed shapes: order topes and the `Ext` extension-type helpers.
//!
//! A shape is an arity `n` together with a positive tope: a formula built from
//! order atoms `u <= v`, conjunction and disjunction, with no negation. The
//! atoms range over the shape's coordinates and the two constants `0` (bottom)
//! and `1` (top). Node identifiers are `0` for the bottom, `1` for the top and
//! `2 + k` for coordinate `k`.
//!
//! A conjunction of order atoms is satisfiable exactly when its transitive
//! closure does not derive `1 <= 0`; it implies a conjunction `B` exactly when
//! every edge of `B` is in the closure, using the axioms `0 <= x` and
//! `x <= 1`. Disjunctions are compared branch by branch. The solver is sound
//! and complete for the strict interval (Riehl–Shulman, §3.1).

use std::rc::Rc;

use crate::arena::{Tag, TermId};
use crate::core::{Failure, Kind, check_depth};
use crate::face::Dim;
use crate::value::{Closure, Env, Evaluator, Levels, Neutral, Spine, Val, WallVal, env_cons_dim};

/// An order atom `a <= b` over shape nodes.
pub(crate) type Edge = (u8, u8);

/// The bottom constant.
pub(crate) const BOTTOM: u8 = 0;
/// The top constant.
pub(crate) const TOP: u8 = 1;
/// Node identifier of coordinate zero.
pub(crate) const FIRST_COORDINATE: u8 = 2;

/// A tope in canonical disjunctive normal form.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub(crate) struct Tope {
    branches: Vec<Vec<Edge>>,
}

impl Tope {
    /// The empty disjunction: unsatisfiable.
    pub(crate) fn bottom() -> Self {
        Self {
            branches: Vec::new(),
        }
    }

    /// The empty conjunction: always true.
    pub(crate) fn top() -> Self {
        Self {
            branches: vec![Vec::new()],
        }
    }

    /// The single atom `a <= b`.
    pub(crate) fn atom(a: u8, b: u8) -> Self {
        Self::normalize(vec![vec![(a, b)]])
    }

    pub(crate) fn is_top(&self) -> bool {
        self.branches.len() == 1 && self.branches[0].is_empty()
    }

    pub(crate) fn is_bottom(&self) -> bool {
        self.branches.is_empty()
    }

    /// Whether every atom stays inside a shape of the given arity.
    pub(crate) fn within(&self, arity: u8) -> bool {
        let limit = FIRST_COORDINATE + arity;
        self.branches
            .iter()
            .flatten()
            .all(|(a, b)| *a < limit && *b < limit)
    }

    pub(crate) fn and(&self, other: &Tope) -> Tope {
        let mut branches = Vec::new();
        for left in &self.branches {
            for right in &other.branches {
                let mut edges = left.clone();
                edges.extend(right.iter().copied());
                branches.push(edges);
            }
        }
        Self::normalize(branches)
    }

    pub(crate) fn or(&self, other: &Tope) -> Tope {
        let mut branches = self.branches.clone();
        branches.extend(other.branches.iter().cloned());
        Self::normalize(branches)
    }

    /// Substitute an endpoint for coordinate `k`.
    pub(crate) fn substitute(&self, coordinate: u8, end: bool) -> Tope {
        let node = FIRST_COORDINATE + coordinate;
        let value = if end { TOP } else { BOTTOM };
        let branches = self
            .branches
            .iter()
            .map(|branch| {
                branch
                    .iter()
                    .map(|(a, b)| {
                        (
                            if *a == node { value } else { *a },
                            if *b == node { value } else { *b },
                        )
                    })
                    .collect()
            })
            .collect();
        Self::normalize(branches)
    }

    /// Substitute a list of coordinate endpoints in order.
    pub(crate) fn restrict(&self, assignment: &[(u8, bool)]) -> Tope {
        let mut result = self.clone();
        for (coordinate, end) in assignment {
            result = result.substitute(*coordinate, *end);
        }
        result
    }

    /// Whether every model of `self` satisfies `other`.
    pub(crate) fn implies(&self, other: &Tope) -> bool {
        if other.is_top() {
            return true;
        }
        for branch in &self.branches {
            let nodes = Self::node_count(std::slice::from_ref(branch), other);
            let reach = Self::closure(branch, nodes);
            if !other
                .branches
                .iter()
                .any(|target| Self::implied_by(&reach, target))
            {
                return false;
            }
        }
        true
    }

    #[cfg(test)]
    pub(crate) fn satisfiable(&self) -> bool {
        !self.is_bottom()
    }

    /// For each branch, the coordinates the branch pins to an endpoint.
    ///
    /// A coordinate is pinned to `0` when the closure derives `x <= 0`, and to
    /// `1` when it derives `1 <= x`. Unpinned coordinates are absent.
    pub(crate) fn branch_assignments(&self) -> Vec<Vec<(u8, bool)>> {
        let nodes = Self::node_count(&self.branches, &Tope::top());
        let mut out = Vec::with_capacity(self.branches.len());
        for branch in &self.branches {
            let reach = Self::closure(branch, nodes);
            let mut assignment = Vec::new();
            for node in FIRST_COORDINATE..nodes as u8 {
                let zero = reach[node as usize] & 1 != 0;
                let one = reach[TOP as usize] & (1u64 << node) != 0;
                if zero {
                    assignment.push((node - FIRST_COORDINATE, false));
                } else if one {
                    assignment.push((node - FIRST_COORDINATE, true));
                }
            }
            out.push(assignment);
        }
        out
    }

    /// For each branch, coordinates identified by antisymmetry.
    ///
    /// Two coordinates that reach each other are equal on the branch: the
    /// order is antisymmetric. Each identified coordinate is mapped to the
    /// smallest coordinate of its class. Classes pinned to an endpoint are
    /// absent, since the endpoint pins already force the equality.
    pub(crate) fn branch_identifications(&self) -> Vec<Vec<(u8, u8)>> {
        let nodes = Self::node_count(&self.branches, &Tope::top());
        let mut out = Vec::with_capacity(self.branches.len());
        for branch in &self.branches {
            let reach = Self::closure(branch, nodes);
            let mut result = Vec::new();
            for a in FIRST_COORDINATE..nodes as u8 {
                let pinned = reach[a as usize] & 1 != 0 || reach[TOP as usize] & (1u64 << a) != 0;
                if pinned {
                    continue;
                }
                let mut canonical = a;
                for b in FIRST_COORDINATE..a {
                    let ab = reach[a as usize] & (1u64 << b) != 0;
                    let ba = reach[b as usize] & (1u64 << a) != 0;
                    if ab && ba {
                        canonical = b;
                        break;
                    }
                }
                if canonical != a {
                    result.push((a - FIRST_COORDINATE, canonical - FIRST_COORDINATE));
                }
            }
            out.push(result);
        }
        out
    }

    /// All edges of every branch, for read-back.
    pub(crate) fn branches(&self) -> &[Vec<Edge>] {
        &self.branches
    }

    fn node_count(branches: &[Vec<Edge>], other: &Tope) -> usize {
        let own = branches
            .iter()
            .flatten()
            .map(|(a, b)| usize::from(*a).max(usize::from(*b)))
            .max()
            .unwrap_or(1);
        let theirs = other
            .branches
            .iter()
            .flatten()
            .map(|(a, b)| usize::from(*a).max(usize::from(*b)))
            .max()
            .unwrap_or(1);
        own.max(theirs) + 1
    }

    /// Weak transitive closure with the axioms `0 <= x` and `x <= 1`.
    fn closure(edges: &[Edge], nodes: usize) -> Vec<u64> {
        debug_assert!(nodes <= 64, "shape arity is bounded by three");
        let mut reach = vec![0u64; nodes];
        for (index, row) in reach.iter_mut().enumerate() {
            *row = 1u64 << index;
        }
        // The bottom is below everything and everything is below the top.
        reach[0] = if nodes == 64 {
            u64::MAX
        } else {
            (1u64 << nodes) - 1
        };
        for row in reach.iter_mut() {
            *row |= 1 << 1;
        }
        for (a, b) in edges {
            reach[usize::from(*a)] |= 1u64 << b;
        }
        for pivot in 0..nodes {
            let via = reach[pivot];
            for row in reach.iter_mut() {
                if *row & (1u64 << pivot) != 0 {
                    *row |= via;
                }
            }
        }
        reach
    }

    fn implied_by(reach: &[u64], target: &[Edge]) -> bool {
        target
            .iter()
            .all(|(a, b)| reach[usize::from(*a)] & (1u64 << b) != 0)
    }

    pub(crate) fn normalize(branches: Vec<Vec<Edge>>) -> Self {
        let nodes = Self::node_count(&branches, &Tope::top());
        let mut kept: Vec<Vec<Edge>> = Vec::new();
        let mut seen: Vec<Vec<Edge>> = Vec::new();
        for mut branch in branches {
            // `x <= x`, `0 <= x` and `x <= 1` hold in every model.
            branch.retain(|(a, b)| a != b && *a != BOTTOM && *b != TOP);
            branch.sort_unstable();
            branch.dedup();
            if seen.contains(&branch) {
                continue;
            }
            seen.push(branch.clone());
            let reach = Self::closure(&branch, nodes);
            if reach[TOP as usize] & 1 != 0 {
                continue;
            }
            kept.push(branch);
        }
        let mut out: Vec<Vec<Edge>> = Vec::new();
        for branch in kept {
            let reach = Self::closure(&branch, nodes);
            if out.iter().any(|old| Self::implied_by(&reach, old)) {
                continue;
            }
            out.retain(|old| {
                let old_reach = Self::closure(old, nodes);
                !Self::implied_by(&old_reach, &branch)
            });
            out.push(branch);
        }
        Self { branches: out }
    }
}

// ---------------------------------------------------------------------------
// Evaluation, read-back, restriction and conversion for extension types.
//
// These helpers live here so that `value.rs` and `conv.rs` only dispatch.
// ---------------------------------------------------------------------------

/// The node identifier of a dimension term inside a shape of the given arity.
fn node_of(dim: &Dim, base: u32, arity: u8) -> Result<u8, Failure> {
    if dim.is_zero() {
        return Ok(BOTTOM);
    }
    if dim.is_one() {
        return Ok(TOP);
    }
    let Some(level) = dim.as_var() else {
        return Err(Failure::new(
            Kind::IllTyped,
            "EX.8",
            "compound dimension in a tope atom",
        ));
    };
    if level < base as usize || level >= (base + u32::from(arity)) as usize {
        return Err(Failure::new(
            Kind::IllScoped,
            "SC.0",
            "tope atom mentions a dimension outside the shape",
        ));
    }
    Ok(FIRST_COORDINATE + (level as u32 - base) as u8)
}

/// Evaluate a tope term in an environment whose innermost `arity` dimensions
/// are the shape's coordinates, starting at level `base`.
pub(crate) fn eval_tope(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    base: u32,
    arity: u8,
    depth: u32,
) -> Result<Tope, Failure> {
    check_depth(depth)?;
    ev.budget.spend(1)?;
    let node = ev.arena.node(id);
    match node.tag {
        Tag::TopeTop => Ok(Tope::top()),
        Tag::TopeBot => Ok(Tope::bottom()),
        Tag::TopeAnd => {
            let a = eval_tope(ev, node.a, env, base, arity, depth + 1)?;
            let b = eval_tope(ev, node.b, env, base, arity, depth + 1)?;
            Ok(a.and(&b))
        }
        Tag::TopeOr => {
            let a = eval_tope(ev, node.a, env, base, arity, depth + 1)?;
            let b = eval_tope(ev, node.b, env, base, arity, depth + 1)?;
            Ok(a.or(&b))
        }
        Tag::TopeLe => {
            let a = ev.eval_dim(node.a, env, depth + 1)?;
            let b = ev.eval_dim(node.b, env, depth + 1)?;
            Ok(Tope::atom(
                node_of(&a, base, arity)?,
                node_of(&b, base, arity)?,
            ))
        }
        Tag::DNot => Err(Failure::new(
            Kind::IllTyped,
            "SC.0",
            "directed shapes are positive: no negation",
        )),
        Tag::FaceTop | Tag::FaceBot | Tag::FaceEq | Tag::FaceAnd | Tag::FaceOr | Tag::FaceNot => {
            Err(Failure::new(
                Kind::IllTyped,
                "SC.0",
                "a cube face formula used as a tope",
            ))
        }
        _ => Err(Failure::new(Kind::IllTyped, "EX.8", "not a tope term")),
    }
}

/// Evaluate a dimension list term.
pub(crate) fn eval_dims(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Vec<Dim>, Failure> {
    check_depth(depth)?;
    let mut dims = Vec::new();
    let mut cursor = id;
    loop {
        let node = ev.arena.node(cursor);
        match node.tag {
            Tag::DimsNil => break,
            Tag::DimsCons => {
                dims.push(ev.eval_dim(node.a, env, depth + 1)?);
                cursor = node.b;
            }
            _ => {
                return Err(Failure::new(
                    Kind::IllTyped,
                    "EX.5",
                    "malformed dimension list",
                ));
            }
        }
    }
    Ok(dims)
}

fn eval_walls(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    _depth: u32,
) -> Result<Vec<WallVal>, Failure> {
    let mut walls = Vec::new();
    let mut cursor = id;
    loop {
        let node = ev.arena.node(cursor);
        match node.tag {
            Tag::WallsEmpty => break,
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
            _ => {
                return Err(Failure::new(Kind::IllTyped, "KN.2", "malformed wall list"));
            }
        }
    }
    Ok(walls)
}

/// Evaluate an extension type `Ext(n, φ, A, walls)`.
pub(crate) fn eval_ext_type(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let node = ev.arena.node(id);
    let arity = node.a;
    if arity > 3 {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "EX.8",
            "extension arity above three",
        ));
    }
    Ok(Rc::new(Val::Ext {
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

/// Evaluate `Hom(A, x, y)` as the one-dimensional extension type.
pub(crate) fn eval_hom_type(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    _depth: u32,
) -> Result<Rc<Val>, Failure> {
    let node = ev.arena.node(id);
    let zero = ev.arena.d0();
    let one = ev.arena.d1();
    let coordinate = ev.arena.dvar(0);
    let first = ev.arena.tope_le(coordinate, zero);
    let second = ev.arena.tope_le(one, coordinate);
    let phi = ev.arena.tope_or(first, second);
    Ok(Rc::new(Val::Ext {
        arity: 1,
        phi: Closure {
            env: env.clone(),
            body: phi,
        },
        family: Closure {
            env: env.clone(),
            body: node.a,
        },
        walls: vec![
            WallVal {
                face: Closure {
                    env: env.clone(),
                    body: first,
                },
                term: Closure {
                    env: env.clone(),
                    body: node.b,
                },
            },
            WallVal {
                face: Closure {
                    env: env.clone(),
                    body: second,
                },
                term: Closure {
                    env: env.clone(),
                    body: node.c,
                },
            },
        ],
    }))
}

/// Evaluate an extension application without its type.
pub(crate) fn eval_ext_app(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let node = ev.arena.node(id);
    let ext = ev.eval(node.a, env, depth + 1)?;
    let dims = eval_dims(ev, node.b, env, depth + 1)?;
    ev.apply_ext(&ext, None, dims, depth + 1)
}

/// Evaluate a closure under `arity` fresh shape dimensions starting at `start`.
pub(crate) fn eval_ext_closure(
    ev: &mut Evaluator,
    closure: &Closure,
    start: u32,
    arity: u8,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let mut env = closure.env.clone();
    for offset in 0..u32::from(arity) {
        env = env_cons_dim(Dim::var((start + offset) as usize), &env);
    }
    ev.eval(closure.body, &env, depth + 1)
}

/// Evaluate a tope closure under `arity` fresh shape dimensions.
fn eval_tope_closure(
    ev: &mut Evaluator,
    closure: &Closure,
    _start: u32,
    arity: u8,
    depth: u32,
) -> Result<Tope, Failure> {
    let base = crate::value::count_dim(&closure.env);
    let mut env = closure.env.clone();
    for offset in 0..u32::from(arity) {
        env = env_cons_dim(Dim::var((base + offset) as usize), &env);
    }
    eval_tope(ev, closure.body, &env, base, arity, depth + 1)
}

/// Evaluate a tope term with the applied dimensions as coordinates.
///
/// Unlike `eval_tope`, the coordinates are matched by the *value* of each
/// applied dimension, so an application at a partial assignment such as
/// `(i, 0)` can still decide a wall whose face only mentions the second
/// coordinate. Returns `None` when an atom mentions a dimension that is not
/// one of the applied dimensions.
fn tope_at(
    ev: &mut Evaluator,
    id: TermId,
    env: &Env,
    dims: &[Dim],
    depth: u32,
) -> Result<Option<Tope>, Failure> {
    check_depth(depth)?;
    let node = ev.arena.node(id);
    let node_of = |dim: &Dim| -> Option<u8> {
        if dim.is_zero() {
            return Some(BOTTOM);
        }
        if dim.is_one() {
            return Some(TOP);
        }
        dims.iter()
            .position(|applied| applied == dim)
            .map(|index| FIRST_COORDINATE + index as u8)
    };
    Ok(match node.tag {
        Tag::TopeTop => Some(Tope::top()),
        Tag::TopeBot => Some(Tope::bottom()),
        Tag::TopeAnd => {
            let a = tope_at(ev, node.a, env, dims, depth + 1)?;
            let b = tope_at(ev, node.b, env, dims, depth + 1)?;
            match (a, b) {
                (Some(a), Some(b)) => Some(a.and(&b)),
                _ => None,
            }
        }
        Tag::TopeOr => {
            let a = tope_at(ev, node.a, env, dims, depth + 1)?;
            let b = tope_at(ev, node.b, env, dims, depth + 1)?;
            match (a, b) {
                (Some(a), Some(b)) => Some(a.or(&b)),
                _ => None,
            }
        }
        Tag::TopeLe => {
            let a = ev.eval_dim(node.a, env, depth + 1)?;
            let b = ev.eval_dim(node.b, env, depth + 1)?;
            match (node_of(&a), node_of(&b)) {
                (Some(a), Some(b)) => Some(Tope::atom(a, b)),
                _ => None,
            }
        }
        _ => None,
    })
}

/// The boundary value of an extension application at concrete endpoints.
///
/// Returns the wall value whose tope the endpoint assignment satisfies, if
/// any. This is the rule `f(s) = a[s/t]` of Figure 4 at points.
pub(crate) fn ext_boundary(
    ev: &mut Evaluator,
    ty: &Rc<Val>,
    dims: &[Dim],
    depth: u32,
) -> Result<Option<Rc<Val>>, Failure> {
    let Val::Ext { arity, walls, .. } = &**ty else {
        return Ok(None);
    };
    if dims.len() != usize::from(*arity) {
        return Ok(None);
    }
    for wall in walls {
        let mut env = wall.face.env.clone();
        for dim in dims {
            env = env_cons_dim(dim.clone(), &env);
        }
        let face = tope_at(ev, wall.face.body, &env, dims, depth + 1)?;
        if face.is_some_and(|face| face.is_top()) {
            let mut env = wall.term.env.clone();
            for dim in dims {
                env = env_cons_dim(dim.clone(), &env);
            }
            return Ok(Some(ev.eval(wall.term.body, &env, depth + 1)?));
        }
    }
    Ok(None)
}

impl<'a> Evaluator<'a> {
    /// Apply an extension element to a list of dimensions.
    ///
    /// A literal abstraction beta-reduces. A neutral application computes the
    /// boundary equation when the type is known and every dimension is an
    /// endpoint (the rule `f(s) = a[s/t]` of Figure 4); otherwise it stays
    /// neutral.
    pub(crate) fn apply_ext(
        &mut self,
        ext: &Rc<Val>,
        ty: Option<&Rc<Val>>,
        dims: Vec<Dim>,
        depth: u32,
    ) -> Result<Rc<Val>, Failure> {
        check_depth(depth)?;
        self.budget.spend(1)?;
        match &**ext {
            Val::ExtLam { arity, body } => {
                if dims.len() != usize::from(*arity) {
                    return Err(Failure::new(
                        Kind::IllTyped,
                        "EX.5",
                        "extension application arity mismatch",
                    ));
                }
                let mut env = body.env.clone();
                for dim in &dims {
                    env = env_cons_dim(dim.clone(), &env);
                }
                self.eval(body.body, &env, depth + 1)
            }
            Val::Ne(neutral) => {
                let ty = ty.or(neutral.ty.as_ref());
                if let Some(ty) = ty
                    && let Some(value) = ext_boundary(self, ty, &dims, depth + 1)?
                {
                    return Ok(value);
                }
                let mut spine = neutral.spine.clone();
                spine.push(Spine::ExtApp {
                    dims,
                    ty: ty.cloned(),
                });
                Ok(Rc::new(Val::Ne(Neutral {
                    head: neutral.head.clone(),
                    spine,
                    ty: neutral.ty.clone(),
                })))
            }
            _ => Err(Failure::new(
                Kind::IllTyped,
                "EX.5",
                "application of a non-extension element",
            )),
        }
    }
}

fn quote_node(ev: &mut Evaluator, arity: u8, node: u8) -> TermId {
    match node {
        BOTTOM => ev.arena.d0(),
        TOP => ev.arena.d1(),
        _ => {
            let coordinate = node - FIRST_COORDINATE;
            ev.arena.dvar(u32::from(arity - 1 - coordinate))
        }
    }
}

/// Read a tope back to a term, under a context whose innermost `arity`
/// dimensions are the shape's coordinates.
pub(crate) fn quote_tope(ev: &mut Evaluator, tope: &Tope, arity: u8) -> TermId {
    let mut disjunction: Option<TermId> = None;
    for branch in tope.branches() {
        let mut conjunction: Option<TermId> = None;
        for (a, b) in branch {
            let left = quote_node(ev, arity, *a);
            let right = quote_node(ev, arity, *b);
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

fn quote_tope_closure(
    ev: &mut Evaluator,
    closure: &Closure,
    start: u32,
    arity: u8,
    depth: u32,
) -> Result<TermId, Failure> {
    let tope = eval_tope_closure(ev, closure, start, arity, depth + 1)?;
    Ok(quote_tope(ev, &tope, arity))
}

pub(crate) fn quote_dims(
    ev: &mut Evaluator,
    levels: Levels,
    dims: &[Dim],
    depth: u32,
) -> Result<TermId, Failure> {
    let mut rest = ev.arena.dims_nil();
    for dim in dims.iter().rev() {
        let dim = ev.quote_dim(levels, dim, depth + 1)?;
        rest = ev.arena.dims_cons(dim, rest);
    }
    Ok(rest)
}

/// Read an extension type back to a term.
pub(crate) fn quote_ext(
    ev: &mut Evaluator,
    levels: Levels,
    value: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    let Val::Ext {
        arity,
        phi,
        family,
        walls,
    } = &**value
    else {
        return Err(crate::arena::internal(
            "IN.6: quote of a non-extension type",
        ));
    };
    let start = crate::value::count_dim(&family.env);
    let inner = Levels::new(levels.ord, start + u32::from(*arity));
    let phi = quote_tope_closure(ev, phi, start, *arity, depth + 1)?;
    let family_value = eval_ext_closure(ev, family, start, *arity, depth + 1)?;
    let family = ev.quote(inner, &family_value, depth + 1)?;
    let mut rest = ev.arena.walls_empty();
    for wall in walls.iter().rev() {
        let face = quote_tope_closure(ev, &wall.face, start, *arity, depth + 1)?;
        let term_value = eval_ext_closure(ev, &wall.term, start, *arity, depth + 1)?;
        let term = ev.quote(inner, &term_value, depth + 1)?;
        rest = ev.arena.wall(face, term, rest);
    }
    Ok(ev.arena.ext(u32::from(*arity), phi, family, rest))
}

/// Read an extension abstraction back to a term.
pub(crate) fn quote_ext_lam(
    ev: &mut Evaluator,
    levels: Levels,
    value: &Rc<Val>,
    depth: u32,
) -> Result<TermId, Failure> {
    let Val::ExtLam { arity, body } = &**value else {
        return Err(crate::arena::internal("IN.7: quote of a non-extension"));
    };
    let start = crate::value::count_dim(&body.env);
    let inner = Levels::new(levels.ord, start + u32::from(*arity));
    let body_value = eval_ext_closure(ev, body, start, *arity, depth + 1)?;
    let body = ev.quote(inner, &body_value, depth + 1)?;
    Ok(ev.arena.ext_lam(u32::from(*arity), body))
}

/// Substitute a dimension term inside an extension value.
pub(crate) fn restrict_ext(
    ev: &mut Evaluator,
    value: &Rc<Val>,
    level: usize,
    target: &Dim,
    depth: u32,
) -> Result<Rc<Val>, Failure> {
    let Val::Ext {
        arity,
        phi,
        family,
        walls,
    } = &**value
    else {
        return Err(crate::arena::internal(
            "IN.8: restriction of a non-extension type",
        ));
    };
    let mut restricted = Vec::with_capacity(walls.len());
    for wall in walls {
        restricted.push(WallVal {
            face: ev.restrict_closure(&wall.face, level, target, depth + 1)?,
            term: ev.restrict_closure(&wall.term, level, target, depth + 1)?,
        });
    }
    Ok(Rc::new(Val::Ext {
        arity: *arity,
        phi: ev.restrict_closure(phi, level, target, depth + 1)?,
        family: ev.restrict_closure(family, level, target, depth + 1)?,
        walls: restricted,
    }))
}

/// eta for extension elements: compare pointwise at fresh dimensions.
pub(crate) fn conv_ext(
    ev: &mut Evaluator,
    levels: Levels,
    ty: &Rc<Val>,
    a: &Rc<Val>,
    b: &Rc<Val>,
    depth: u32,
) -> Result<bool, Failure> {
    let Val::Ext { arity, family, .. } = &**ty else {
        return Ok(false);
    };
    let start = crate::value::count_dim(&family.env);
    let mut dims = Vec::with_capacity(usize::from(*arity));
    for offset in 0..u32::from(*arity) {
        dims.push(Dim::var((start + offset) as usize));
    }
    let left = ev.apply_ext(a, Some(ty), dims.clone(), depth + 1)?;
    let right = ev.apply_ext(b, Some(ty), dims, depth + 1)?;
    let family_value = eval_ext_closure(ev, family, start, *arity, depth + 1)?;
    let inner = Levels::new(levels.ord, start + u32::from(*arity));
    ev.conv(inner, &family_value, &left, &right, depth + 1)
}

/// Compare two extension types: same arity, equivalent families, and the same
/// boundary.
#[allow(clippy::too_many_arguments)]
pub(crate) fn conv_ext_type(
    ev: &mut Evaluator,
    levels: Levels,
    a: &Rc<Val>,
    b: &Rc<Val>,
    first_arity: u8,
    second_arity: u8,
    first_family: &Closure,
    second_family: &Closure,
    depth: u32,
) -> Result<bool, Failure> {
    if first_arity != second_arity {
        return Ok(false);
    }
    let start = crate::value::count_dim(&first_family.env);
    let family = eval_ext_closure(ev, first_family, start, first_arity, depth + 1)?;
    let other_family = eval_ext_closure(ev, second_family, start, first_arity, depth + 1)?;
    let inner = Levels::new(levels.ord, start + u32::from(first_arity));
    if !ev.conv_type(inner, &family, &other_family, depth + 1)? {
        return Ok(false);
    }
    let (
        Val::Ext {
            phi: p1, walls: w1, ..
        },
        Val::Ext {
            phi: p2, walls: w2, ..
        },
    ) = (&**a, &**b)
    else {
        return Ok(false);
    };
    if w1.len() != w2.len() {
        return Ok(false);
    }
    let phi1 = eval_tope_closure(ev, p1, start, first_arity, depth + 1)?;
    let phi2 = eval_tope_closure(ev, p2, start, first_arity, depth + 1)?;
    if phi1 != phi2 {
        return Ok(false);
    }
    for (left, right) in w1.iter().zip(w2) {
        let face1 = eval_tope_closure(ev, &left.face, start, first_arity, depth + 1)?;
        let face2 = eval_tope_closure(ev, &right.face, start, first_arity, depth + 1)?;
        if face1 != face2 {
            return Ok(false);
        }
        let term1 = eval_ext_closure(ev, &left.term, start, first_arity, depth + 1)?;
        let term2 = eval_ext_closure(ev, &right.term, start, first_arity, depth + 1)?;
        if !ev.conv(inner, &family, &term1, &term2, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Compare two elements only under a tope.
///
/// Each DNF branch pins some coordinates to endpoints; the values are
/// restricted by those pins and compared. Unpinned branches are compared in the
/// full context, which is stronger and therefore sound.
#[allow(clippy::too_many_arguments)]
pub(crate) fn conv_under_tope(
    ev: &mut Evaluator,
    levels: Levels,
    start: u32,
    tope: &Tope,
    ty: &Rc<Val>,
    a: &Rc<Val>,
    b: &Rc<Val>,
    depth: u32,
) -> Result<bool, Failure> {
    if tope.is_top() {
        return ev.conv(levels, ty, a, b, depth + 1);
    }
    let identifications = tope.branch_identifications();
    for (index, assignment) in tope.branch_assignments().iter().enumerate() {
        if tope.restrict(assignment).is_bottom() {
            continue;
        }
        let mut ty = ty.clone();
        let mut left = a.clone();
        let mut right = b.clone();
        for (coordinate, end) in assignment {
            let level = start as usize + usize::from(*coordinate);
            ty = ev.restrict(&ty, level, *end, depth + 1)?;
            left = ev.restrict(&left, level, *end, depth + 1)?;
            right = ev.restrict(&right, level, *end, depth + 1)?;
        }
        for (from, to) in &identifications[index] {
            let level = start as usize + usize::from(*from);
            let target = Dim::var(start as usize + usize::from(*to));
            ty = ev.restrict_dim(&ty, level, &target, depth + 1)?;
            left = ev.restrict_dim(&left, level, &target, depth + 1)?;
            right = ev.restrict_dim(&right, level, &target, depth + 1)?;
        }
        if !ev.conv(levels, &ty, &left, &right, depth + 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::arena::Arena;
    use crate::core::{Budget, Limits};
    use crate::value::{Closure, Head, Levels, Neutral, Val, env_cons_dim, env_cons_ord, neutral};

    /// An atom over the two-coordinate shape; `None` marks a constant.
    fn all_atoms() -> Vec<(u8, u8)> {
        let nodes = [BOTTOM, TOP, FIRST_COORDINATE, FIRST_COORDINATE + 1];
        let mut atoms = Vec::new();
        for a in nodes {
            for b in nodes {
                if a != b {
                    atoms.push((a, b));
                }
            }
        }
        atoms
    }

    /// A concrete model of a shape with the given coordinates.
    ///
    /// The interval is sampled at `{0, mid, 1}`; any satisfiable conjunction of
    /// order atoms has a model of this shape (all unpinned coordinates take the
    /// middle value).
    fn models(n: usize) -> Vec<Vec<u8>> {
        fn extend(prefix: &mut Vec<u8>, n: usize, out: &mut Vec<Vec<u8>>) {
            if prefix.len() == n {
                out.push(prefix.clone());
                return;
            }
            for value in 0..3u8 {
                prefix.push(value);
                extend(prefix, n, out);
                prefix.pop();
            }
        }
        let mut out = Vec::new();
        extend(&mut Vec::new(), n, &mut out);
        out
    }

    fn value_of(node: u8, model: &[u8]) -> u8 {
        match node {
            BOTTOM => 0,
            TOP => 2,
            other => model[usize::from(other - FIRST_COORDINATE)],
        }
    }

    fn holds(edges: &[Edge], model: &[u8]) -> bool {
        edges
            .iter()
            .all(|(a, b)| value_of(*a, model) <= value_of(*b, model))
    }

    fn brute_satisfiable(branches: &[Vec<Edge>], n: usize) -> bool {
        models(n)
            .iter()
            .any(|model| branches.iter().any(|branch| holds(branch, model)))
    }

    fn brute_implies(a: &[Vec<Edge>], b: &[Vec<Edge>], n: usize) -> bool {
        models(n)
            .iter()
            .filter(|model| a.iter().any(|branch| holds(branch, model)))
            .all(|model| b.iter().any(|branch| holds(branch, model)))
    }

    #[test]
    fn all_conjunctions_of_two_coordinates_match_brute_force() {
        let atoms = all_atoms();
        assert_eq!(atoms.len(), 12);
        for mask in 0u32..(1 << atoms.len()) {
            let branch: Vec<Edge> = atoms
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, atom)| *atom)
                .collect();
            let tope = Tope::normalize(vec![branch.clone()]);
            assert_eq!(
                tope.satisfiable(),
                brute_satisfiable(std::slice::from_ref(&branch), 2),
                "satisfiability of {branch:?}"
            );
        }
    }

    #[test]
    fn all_pairs_of_sampled_disjunctions_match_brute_force() {
        let atoms = all_atoms();
        // A deterministic pseudo-random sample of disjunctions, each of up to
        // three conjunctions.
        let mut seed: u64 = 0x5eed;
        let mut next = |bound: usize| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((seed >> 33) as usize) % bound
        };
        let mut topes = Vec::new();
        for _ in 0..400 {
            let mut branches = Vec::new();
            for _ in 0..(1 + next(3)) {
                let mut branch = Vec::new();
                for atom in &atoms {
                    if next(2) == 1 {
                        branch.push(*atom);
                    }
                }
                branches.push(branch);
            }
            topes.push(branches);
        }
        for (i, left) in topes.iter().enumerate() {
            let left_tope = Tope::normalize(left.clone());
            for right in topes.iter().skip(i) {
                // Only compare to the ones that are still satisfiable; the
                // normalised forms drop empty branches.
                if !left_tope.satisfiable() {
                    continue;
                }
                let right_tope = Tope::normalize(right.clone());
                if !right_tope.satisfiable() {
                    continue;
                }
                assert_eq!(
                    left_tope.implies(&right_tope),
                    brute_implies(&left_tope.branches, &right_tope.branches, 2),
                    "implication {left:?} => {right:?}"
                );
            }
        }
    }

    #[test]
    fn endpoints_and_the_strict_interval() {
        assert!(Tope::atom(BOTTOM, TOP).is_top());
        let strict = Tope::atom(TOP, BOTTOM);
        assert!(strict.is_bottom());
        // `x <= 0` pins the coordinate to zero.
        let pinned = Tope::atom(FIRST_COORDINATE, BOTTOM);
        assert_eq!(pinned.branch_assignments(), vec![vec![(0u8, false)]]);
        // `1 <= x` pins it to one.
        let pinned = Tope::atom(TOP, FIRST_COORDINATE);
        assert_eq!(pinned.branch_assignments(), vec![vec![(0u8, true)]]);
        // An order between two coordinates pins neither.
        let free = Tope::atom(FIRST_COORDINATE, FIRST_COORDINATE + 1);
        assert_eq!(free.branch_assignments(), vec![Vec::new()]);
    }

    #[test]
    fn substitution_and_conjunction() {
        let inner = Tope::atom(FIRST_COORDINATE, FIRST_COORDINATE + 1);
        let left = inner.substitute(0, false);
        assert_eq!(left, Tope::top());
        let left = inner.substitute(1, false);
        assert_eq!(left, Tope::atom(FIRST_COORDINATE, BOTTOM));
        // `1 <= x` together with `x <= 0` derives `1 <= 0`.
        let meet = left.and(&Tope::atom(TOP, FIRST_COORDINATE));
        assert!(meet.is_bottom());
        // Disjunction absorbs implied branches.
        let disjunction = Tope::atom(BOTTOM, FIRST_COORDINATE).or(&Tope::top());
        assert!(disjunction.is_top());
    }

    #[test]
    fn branch_assignments_agree_with_models() {
        let atoms = all_atoms();
        for mask in 0u32..(1 << atoms.len()) {
            let branch: Vec<Edge> = atoms
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, atom)| *atom)
                .collect();
            let tope = Tope::normalize(vec![branch.clone()]);
            if tope.is_bottom() {
                continue;
            }
            let assignments = tope.branch_assignments();
            let model_list = models(2);
            let satisfying: Vec<&Vec<u8>> = model_list
                .iter()
                .filter(|model| holds(&branch, model))
                .collect();
            assert!(!satisfying.is_empty());
            for (coordinate, end) in &assignments[0] {
                let value = if *end { 2 } else { 0 };
                assert!(
                    satisfying
                        .iter()
                        .all(|model| model[usize::from(*coordinate)] == value),
                    "coordinate {coordinate} pinned to {value} for {branch:?}"
                );
            }
        }
    }

    #[test]
    fn ext_eta_expansion_converts() {
        // `f` and `ext-lam (i. f i)` are convertible at an extension type.
        let mut arena = Arena::new();
        let two = arena.two();
        let top = arena.tope_top();
        let walls = arena.walls_empty();
        let ext = arena.ext(1, top, two, walls);
        let coordinate = arena.dvar(0);
        let nil = arena.dims_nil();
        let dims = arena.dims_cons(coordinate, nil);
        let variable = arena.var(0);
        let body = arena.ext_app(variable, dims);
        let f = neutral(0);
        let env = env_cons_ord(f.clone(), &None);
        let eta = Rc::new(Val::ExtLam {
            arity: 1,
            body: Closure { env, body },
        });
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let type_value = evaluator.eval(ext, &None, 0).expect("type");
        assert!(
            evaluator
                .conv(Levels::new(1, 0), &type_value, &f, &eta, 0)
                .expect("conv")
        );
    }

    #[test]
    fn ext_boundary_computes_for_a_neutral() {
        // `f : Ext(1, i <= 0, Two, [(i <= 0) ↦ 0₂])`; at `i = 0` the boundary
        // equation gives the wall value, and at a variable the application
        // stays neutral.
        let mut arena = Arena::new();
        let coordinate = arena.dvar(0);
        let zero = arena.d0();
        let face = arena.tope_le(coordinate, zero);
        let two = arena.two();
        let zero_term = arena.two0();
        let walls = arena.walls_empty();
        let walls = arena.wall(face, zero_term, walls);
        let ext = arena.ext(1, face, two, walls);
        let f = Rc::new(Val::Ne(Neutral {
            head: Head::Var(0),
            spine: Vec::new(),
            ty: None,
        }));
        let mut budget = Budget::new(&Limits::default());
        let mut evaluator = Evaluator::new(&mut arena, &[], &mut budget);
        let type_value = evaluator.eval(ext, &None, 0).expect("type");
        let value = evaluator
            .apply_ext(&f, Some(&type_value), vec![Dim::zero()], 0)
            .expect("at zero");
        assert!(matches!(&*value, Val::Two0));
        let variable = Dim::var(0);
        let value = evaluator
            .apply_ext(&f, Some(&type_value), vec![variable], 0)
            .expect("at a variable");
        assert!(matches!(
            &*value,
            Val::Ne(Neutral { spine, .. }) if matches!(spine.last(), Some(Spine::ExtApp { .. }))
        ));
        // The empty dimension list is not an extension application of this
        // arity at the value layer; it is rejected by the checker instead.
        let _ = env_cons_dim;
    }
}
