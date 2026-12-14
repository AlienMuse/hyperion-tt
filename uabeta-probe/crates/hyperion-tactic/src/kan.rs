//! Boundary search: `kan` for cubical paths and squares, `segal` for arrows.
//!
//! The approach follows Doré, Cavallo and Mörtberg, "Automating Boundary
//! Filling in Cubical Type Theories" (FSCD 2024, LMCS 2026): general Kan
//! solving is undecidable, so the engine searches a small, useful space and
//! lets the kernel decide every candidate.
//!
//! * 1-cells: a goal `Path A x y` is a walk from `x` to `y` in the graph whose
//!   edges are path hypotheses (each usable forwards or reversed). A walk is
//!   assembled by the standard composite
//!   `λk. comp^i A [k=0 ↦ a, k=1 ↦ q i] (p k)`.
//! * 2-cells: a square is first tried as a *contortion* of one path
//!   hypothesis, `λj i. p r(i, j)` for a De Morgan term `r` (connections
//!   `∧`, `∨`, reversals `¬`, constants) — the contortion problem of the paper
//!   for the De Morgan interval.
//! * Segal arrows: a goal `shom A x z` is a walk of arrow hypotheses, glued
//!   by the library's `compose` with a Segal witness; the empty walk is
//!   `segal-id`.

use hyperion_accel::{Backend, Constraint, Element, Lanes, Shape, enumerate, table};
use hyperion_front::Sexp;

use crate::oracle::Hyp;
use crate::tactic::Engine;
use crate::term::{alpha, as_atom, atom, form, head, items, list, mentions, show, subst, whnf};

/// An edge of a search graph: `term : start → end`.
struct Edge {
    start: Sexp,
    end: Sexp,
    term: Sexp,
}

/// Walks from `from` to `to` of at most `depth` edges, shortest first, each
/// edge used at most once. At most `limit` walks are returned.
fn walks(edges: &[Edge], from: &Sexp, to: &Sexp, depth: usize, limit: usize) -> Vec<Vec<usize>> {
    let mut found = Vec::new();
    let mut frontier: Vec<(Sexp, Vec<usize>)> = vec![(from.clone(), Vec::new())];
    for _ in 0..depth {
        let mut next = Vec::new();
        for (vertex, walk) in &frontier {
            for (index, edge) in edges.iter().enumerate() {
                if walk.contains(&index) || !alpha(&edge.start, vertex) {
                    continue;
                }
                let mut extended = walk.clone();
                extended.push(index);
                if alpha(&edge.end, to) {
                    found.push(extended.clone());
                    if found.len() >= limit {
                        return found;
                    }
                }
                next.push((edge.end.clone(), extended));
            }
        }
        frontier = next;
    }
    found
}

/// The parts of a path type `(path (k) A x y)`, after unfolding.
fn path_parts(engine: &mut Engine, ty: &Sexp) -> Option<(String, Sexp, Sexp, Sexp)> {
    let target = whnf(ty, &engine.oracle.defs, &mut engine.fresh);
    let parts = items(&target);
    if head(&target) != Some("path") || parts.len() != 5 {
        return None;
    }
    let bound = as_atom(items(&parts[1]).first()?)?.to_owned();
    Some((bound, parts[2].clone(), parts[3].clone(), parts[4].clone()))
}

fn plam(dim: &str, body: Sexp) -> Sexp {
    form("plam", vec![list(vec![atom(dim)]), body])
}

fn papp(path: Sexp, dim: Sexp) -> Sexp {
    form("papp", vec![path, dim])
}

/// `λk. p (¬k)`.
fn reverse(engine: &mut Engine, path: &Sexp) -> Sexp {
    let k = engine.fresh.name("k");
    plam(&k, papp(path.clone(), form("dnot", vec![atom(&k)])))
}

/// A path term the checker can synthesise: a variable as is, anything else
/// annotated with its path type (an abstraction only checks).
fn typed(engine: &mut Engine, term: &Sexp, ty: &Sexp, start: &Sexp, end: &Sexp) -> Sexp {
    if as_atom(term).is_some() {
        return term.clone();
    }
    let k = engine.fresh.name("k");
    let path = form(
        "path",
        vec![list(vec![atom(&k)]), ty.clone(), start.clone(), end.clone()],
    );
    form("ann", vec![term.clone(), path])
}

/// `λk. comp^i A [k=0 ↦ a, k=1 ↦ q i] (p k)` for `p : a ≡ b`, `q : b ≡ c`;
/// `p` and `q` must already be synthesisable (see [`typed`]).
fn concat(engine: &mut Engine, ty: &Sexp, start: &Sexp, p: &Sexp, q: &Sexp) -> Sexp {
    let k = engine.fresh.name("k");
    let i = engine.fresh.name("i");
    let walls = form(
        "wall",
        vec![
            form("eq", vec![atom(&k), atom("0")]),
            start.clone(),
            form(
                "wall",
                vec![
                    form("eq", vec![atom(&k), atom("1")]),
                    papp(q.clone(), atom(&i)),
                    atom("[]"),
                ],
            ),
        ],
    );
    let body = form(
        "comp",
        vec![
            list(vec![atom(&i)]),
            ty.clone(),
            papp(p.clone(), atom(&k)),
            walls,
        ],
    );
    plam(&k, body)
}

/// The path hypotheses of a context over the type `ty`, both directions.
fn path_edges(engine: &mut Engine, ctx: &[Hyp], ty: &Sexp) -> Vec<Edge> {
    let mut edges = Vec::new();
    for hyp in ctx {
        let Some((bound, family, start, end)) = path_parts(engine, &hyp.ty) else {
            continue;
        };
        if mentions(&family, &bound) || !alpha(&family, ty) {
            continue;
        }
        let name = atom(&hyp.name);
        let reversed = reverse(engine, &name);
        edges.push(Edge {
            start: start.clone(),
            end: end.clone(),
            term: name,
        });
        edges.push(Edge {
            start: end,
            end: start,
            term: reversed,
        });
    }
    edges
}

/// A De Morgan element as a dimension term over the named dimensions.
fn render(element: &Element, dims: &[&str]) -> Sexp {
    let clause = |c: u16| {
        (0..2 * dims.len())
            .filter(|l| c >> l & 1 == 1)
            .map(|l| {
                let v = atom(dims[l / 2]);
                if l % 2 == 1 { form("dnot", vec![v]) } else { v }
            })
            .reduce(|a, b| form("dand", vec![a, b]))
            .unwrap_or_else(|| atom("d1"))
    };
    element
        .clauses
        .iter()
        .map(|&c| clause(c))
        .reduce(|a, b| form("dor", vec![a, b]))
        .unwrap_or_else(|| atom("d0"))
}

/// The contortions `r(i, j)` of a 1-cell into a square, smallest first: every
/// element of the free De Morgan algebra on `i`, `j` (168 of them) whose
/// values at the corners agree with `corners` (corner `c` has `i = c & 1`,
/// `j = c >> 1`; `None` is unconstrained). The corner filter runs on the
/// accelerated backend; it is a necessary condition only, and every kept
/// candidate still goes to the kernel.
fn contortions(i: &str, j: &str, corners: [Option<bool>; 4]) -> Vec<Sexp> {
    let elements = enumerate(Shape::complete(2));
    let tables: Vec<u64> = elements.iter().map(|e| table(2, e)).collect();
    let required: Vec<(usize, bool)> = corners
        .iter()
        .enumerate()
        .filter_map(|(c, v)| v.map(|v| (c, v)))
        .collect();
    Lanes
        .select(&tables, Constraint::at(&required))
        .into_iter()
        .map(|k| render(&elements[k as usize], &[i, j]))
        .collect()
}

/// A corner point with `(papp h d0)`, `(papp h d1)` of a path hypothesis
/// `h : a ≡ b` read as `a`, `b`.
fn point(engine: &mut Engine, ctx: &[Hyp], pt: &Sexp) -> Sexp {
    if head(pt) == Some("papp")
        && let [_, path, end] = items(pt)
        && let (Some(name), Some(end)) = (as_atom(path), as_atom(end))
        && (end == "d0" || end == "d1")
        && let Some(hyp) = ctx.iter().find(|h| h.name == name)
        && let Some((_, _, a, b)) = path_parts(engine, &hyp.ty.clone())
    {
        return if end == "d0" { a } else { b };
    }
    pt.clone()
}

/// The value `p r(c)` must have at each corner for `p : a ≡ b`: `false` where
/// the corner is `a` (and not `b`), `true` where it is `b` (and not `a`),
/// unconstrained otherwise. Nothing is constrained when `a ≡ b` holds
/// definitionally, so no filler the plain search finds is filtered out.
fn corner_values(
    engine: &mut Engine,
    ctx: &[Hyp],
    base: &Sexp,
    (a, b): (&Sexp, &Sexp),
    points: &[Sexp; 4],
) -> [Option<bool>; 4] {
    let mut out = [None; 4];
    for (c, pt) in points.iter().enumerate() {
        out[c] = match (alpha(pt, a), alpha(pt, b)) {
            (true, false) => Some(false),
            (false, true) => Some(true),
            _ => None,
        };
    }
    if out.iter().any(Option::is_some) {
        let k = engine.fresh.name("k");
        let loop_ty = form(
            "path",
            vec![list(vec![atom(&k)]), base.clone(), a.clone(), b.clone()],
        );
        if engine
            .oracle
            .check(ctx, &loop_ty, &plam(&k, a.clone()))
            .is_ok()
        {
            return [None; 4];
        }
    }
    out
}

const WALK_LIMIT: usize = 64;

/// `kan`: fill a path or a square goal.
pub fn kan(engine: &mut Engine, ctx: &[Hyp], goal: &Sexp, depth: usize) -> Result<Sexp, String> {
    let (bound, family, start, end) = path_parts(engine, goal)
        .ok_or_else(|| format!("kan: the goal {} is not a path type", show(goal)))?;
    let probes = engine.oracle.probes;
    // Degenerate cube: the endpoints may already be definitionally equal.
    let k = engine.fresh.name("k");
    let constant = plam(&k, start.clone());
    if engine.oracle.check(ctx, goal, &constant).is_ok() {
        return Ok(constant);
    }

    if let Some((inner, base, low, high)) = path_parts(engine, &family) {
        // A square: try every contortion of every path hypothesis on `base`
        // whose corner values fit the square's corners.
        if !mentions(&base, &inner) && !mentions(&base, &bound) {
            let j = engine.fresh.name("j");
            let i = engine.fresh.name("i");
            let mut points = Vec::with_capacity(4);
            for end in ["d0", "d1"] {
                for side in [&low, &high] {
                    let at = subst(side, &bound, &atom(end), &mut engine.fresh);
                    points.push(point(engine, ctx, &at));
                }
            }
            let points: [Sexp; 4] = points.try_into().expect("four corners");
            for hyp in ctx {
                let Some((hyp_bound, hyp_family, a, b)) = path_parts(engine, &hyp.ty) else {
                    continue;
                };
                if mentions(&hyp_family, &hyp_bound) || !alpha(&hyp_family, &base) {
                    continue;
                }
                let corners = corner_values(engine, ctx, &base, (&a, &b), &points);
                for r in contortions(&i, &j, corners) {
                    let candidate = plam(&j, plam(&i, papp(atom(&hyp.name), r)));
                    if engine.oracle.check(ctx, goal, &candidate).is_ok() {
                        return Ok(candidate);
                    }
                }
            }
        }
    }

    if !mentions(&family, &bound) {
        let edges = path_edges(engine, ctx, &family);
        for walk in walks(&edges, &start, &end, depth, WALK_LIMIT) {
            let mut term = edges[walk[0]].term.clone();
            let mut reached = edges[walk[0]].end.clone();
            for &index in &walk[1..] {
                let edge = &edges[index];
                let p = typed(engine, &term, &family, &start, &reached);
                let q = typed(engine, &edge.term, &family, &edge.start, &edge.end);
                term = concat(engine, &family, &start, &p, &q);
                reached = edge.end.clone();
            }
            if engine.oracle.check(ctx, goal, &term).is_ok() {
                return Ok(term);
            }
        }
    }
    Err(format!(
        "kan: no filler for {} within depth {depth} ({} kernel probes)",
        show(goal),
        engine.oracle.probes - probes
    ))
}

/// The arguments of `(head a …)` when the head matches.
fn applied<'s>(sexp: &'s Sexp, name: &str, arity: usize) -> Option<&'s [Sexp]> {
    let parts = items(sexp);
    (head(sexp) == Some(name) && parts.len() == arity + 1).then(|| &parts[1..])
}

/// `segal`: compose arrows of a Segal type along a walk.
pub fn segal(engine: &mut Engine, ctx: &[Hyp], goal: &Sexp, depth: usize) -> Result<Sexp, String> {
    let args = applied(goal, "shom", 3).ok_or_else(|| {
        format!(
            "segal: the goal {} is not an arrow `shom A x y`",
            show(goal)
        )
    })?;
    let (ty, start, end) = (&args[0], &args[1], &args[2]);
    let probes = engine.oracle.probes;
    if alpha(start, end) && engine.oracle.has_global("segal-id") {
        let identity = form("segal-id", vec![ty.clone(), start.clone()]);
        if engine.oracle.check(ctx, goal, &identity).is_ok() {
            return Ok(identity);
        }
    }
    let witness = ctx
        .iter()
        .rev()
        .find(|hyp| applied(&hyp.ty, "is-segal", 1).is_some_and(|args| alpha(&args[0], ty)));
    let mut edges = Vec::new();
    for hyp in ctx {
        if let Some([arrow_ty, from, to]) = applied(&hyp.ty, "shom", 3)
            && alpha(arrow_ty, ty)
        {
            edges.push(Edge {
                start: from.clone(),
                end: to.clone(),
                term: atom(&hyp.name),
            });
        }
    }
    for walk in walks(&edges, start, end, depth, WALK_LIMIT) {
        if walk.len() > 1 && (witness.is_none() || !engine.oracle.has_global("compose")) {
            continue;
        }
        let mut term = edges[walk[0]].term.clone();
        let mut reached = edges[walk[0]].end.clone();
        for &index in &walk[1..] {
            let edge = &edges[index];
            let witness = atom(&witness.expect("checked above").name);
            term = form(
                "compose",
                vec![
                    ty.clone(),
                    start.clone(),
                    reached.clone(),
                    edge.end.clone(),
                    term,
                    edge.term.clone(),
                    witness,
                ],
            );
            reached = edge.end.clone();
        }
        if engine.oracle.check(ctx, goal, &term).is_ok() {
            return Ok(term);
        }
    }
    Err(format!(
        "segal: no composite for {} within depth {depth} ({} kernel probes)",
        show(goal),
        engine.oracle.probes - probes
    ))
}
