//! Surface terms for the tactic engine: printing, alpha-equivalence,
//! capture-avoiding substitution, first-order matching and head unfolding.
//!
//! Everything works on the named s-expressions of `hyperion-front`. None of
//! it is trusted: a wrong answer here only produces a candidate the kernel
//! rejects.

use std::collections::HashMap;

use hyperion_front::Sexp;

pub fn atom(name: &str) -> Sexp {
    Sexp::Atom(name.to_owned())
}

pub fn list(items: Vec<Sexp>) -> Sexp {
    Sexp::List(items)
}

/// `(head a b …)`.
pub fn form(head: &str, args: Vec<Sexp>) -> Sexp {
    let mut items = Vec::with_capacity(args.len() + 1);
    items.push(atom(head));
    items.extend(args);
    Sexp::List(items)
}

pub fn show(sexp: &Sexp) -> String {
    let mut out = String::new();
    write(sexp, &mut out);
    out
}

fn write(sexp: &Sexp, out: &mut String) {
    match sexp {
        Sexp::Atom(name) => out.push_str(name),
        Sexp::List(items) => {
            out.push('(');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(' ');
                }
                write(item, out);
            }
            out.push(')');
        }
    }
}

pub fn head(sexp: &Sexp) -> Option<&str> {
    match sexp {
        Sexp::List(items) => match items.first() {
            Some(Sexp::Atom(name)) => Some(name),
            _ => None,
        },
        Sexp::Atom(_) => None,
    }
}

pub fn items(sexp: &Sexp) -> &[Sexp] {
    match sexp {
        Sexp::List(items) => items,
        Sexp::Atom(_) => &[],
    }
}

pub fn as_atom(sexp: &Sexp) -> Option<&str> {
    match sexp {
        Sexp::Atom(name) => Some(name),
        Sexp::List(_) => None,
    }
}

/// The variable named by a binder `(x)` or `(x T)`.
fn binder_name(sexp: &Sexp) -> Option<&str> {
    items(sexp).first().and_then(as_atom)
}

/// For a binding form, the binder slot and the slots it scopes over.
///
/// Forms not listed here bind nothing, which is right for every form the
/// engine generates; for the rarer directed forms it only risks a candidate
/// the kernel then rejects.
fn scope(head: &str, len: usize) -> Option<(usize, std::ops::Range<usize>)> {
    match head {
        "pi" | "sigma" | "lam" | "plam" | "bool-elim" | "nat-elim" | "two-elim" | "text-lam" => {
            Some((1, 2..3))
        }
        "path" => Some((1, 2..3)),
        "comp" => Some((1, 2..len)),
        "text" => Some((1, 2..len)),
        _ => None,
    }
}

/// Structural equality.
pub fn same(a: &Sexp, b: &Sexp) -> bool {
    match (a, b) {
        (Sexp::Atom(x), Sexp::Atom(y)) => x == y,
        (Sexp::List(x), Sexp::List(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(p, q))
        }
        _ => false,
    }
}

/// Rename every binder to its de Bruijn level, so alpha-equivalent terms are
/// structurally equal.
pub fn canon(sexp: &Sexp) -> Sexp {
    canon_in(sexp, &mut Vec::new())
}

fn canon_in(sexp: &Sexp, env: &mut Vec<(String, String)>) -> Sexp {
    match sexp {
        Sexp::Atom(name) => match env.iter().rev().find(|(from, _)| from == name) {
            Some((_, to)) => atom(to),
            None => sexp.clone(),
        },
        Sexp::List(items) => {
            let Some((slot, range)) = head(sexp).and_then(|h| scope(h, items.len())) else {
                return list(items.iter().map(|item| canon_in(item, env)).collect());
            };
            let Some(name) = binder_name(&items[slot]).map(str::to_owned) else {
                return list(items.iter().map(|item| canon_in(item, env)).collect());
            };
            let level = format!("%{}", env.len());
            let mut out = Vec::with_capacity(items.len());
            for (index, item) in items.iter().enumerate() {
                if index == slot {
                    let mut binder: Vec<Sexp> = items_of(item).to_vec();
                    binder[0] = atom(&level);
                    for part in binder.iter_mut().skip(1) {
                        *part = canon_in(part, env);
                    }
                    out.push(list(binder));
                } else if range.contains(&index) {
                    env.push((name.clone(), level.clone()));
                    out.push(canon_in(item, env));
                    env.pop();
                } else {
                    out.push(canon_in(item, env));
                }
            }
            list(out)
        }
    }
}

fn items_of(sexp: &Sexp) -> &[Sexp] {
    items(sexp)
}

/// Alpha-equivalence.
pub fn alpha(a: &Sexp, b: &Sexp) -> bool {
    same(&canon(a), &canon(b))
}

/// Every atom of a term (an over-approximation of its free variables).
fn atoms(sexp: &Sexp, out: &mut Vec<String>) {
    match sexp {
        Sexp::Atom(name) => out.push(name.clone()),
        Sexp::List(items) => items.iter().for_each(|item| atoms(item, out)),
    }
}

pub fn mentions(sexp: &Sexp, name: &str) -> bool {
    match sexp {
        Sexp::Atom(atom) => atom == name,
        Sexp::List(items) => items.iter().any(|item| mentions(item, name)),
    }
}

/// Fresh names that no user term uses: the surface language has no `'`.
pub struct Fresh(u32);

impl Fresh {
    pub fn new() -> Self {
        Self(0)
    }

    pub fn name(&mut self, stem: &str) -> String {
        self.0 += 1;
        format!("{stem}'{}", self.0)
    }
}

impl Default for Fresh {
    fn default() -> Self {
        Self::new()
    }
}

/// Capture-avoiding substitution of `replacement` for the free atom `name`.
pub fn subst(sexp: &Sexp, name: &str, replacement: &Sexp, fresh: &mut Fresh) -> Sexp {
    let mut free = Vec::new();
    atoms(replacement, &mut free);
    subst_in(sexp, name, replacement, &free, fresh)
}

fn subst_in(
    sexp: &Sexp,
    name: &str,
    replacement: &Sexp,
    free: &[String],
    fresh: &mut Fresh,
) -> Sexp {
    match sexp {
        Sexp::Atom(atom) if atom == name => replacement.clone(),
        Sexp::Atom(_) => sexp.clone(),
        Sexp::List(items) => {
            let binding = head(sexp).and_then(|h| scope(h, items.len()));
            let bound = binding
                .as_ref()
                .and_then(|(slot, _)| binder_name(&items[*slot]).map(str::to_owned));
            let (Some((slot, range)), Some(bound)) = (binding, bound) else {
                return list(
                    items
                        .iter()
                        .map(|item| subst_in(item, name, replacement, free, fresh))
                        .collect(),
                );
            };
            let mut out = Vec::with_capacity(items.len());
            // A binder that captures a free atom of the replacement is renamed.
            let renamed = if bound != name && free.contains(&bound) {
                Some(fresh.name(&bound))
            } else {
                None
            };
            for (index, item) in items.iter().enumerate() {
                if index == slot {
                    let mut binder: Vec<Sexp> = items_of(item).to_vec();
                    if let Some(new) = &renamed {
                        binder[0] = atom(new);
                    }
                    for part in binder.iter_mut().skip(1) {
                        *part = subst_in(part, name, replacement, free, fresh);
                    }
                    out.push(list(binder));
                } else if range.contains(&index) {
                    if bound == name {
                        out.push(item.clone());
                        continue;
                    }
                    let body = match &renamed {
                        Some(new) => subst_in(item, &bound, &atom(new), &[], fresh),
                        None => item.clone(),
                    };
                    out.push(subst_in(&body, name, replacement, free, fresh));
                } else {
                    out.push(subst_in(item, name, replacement, free, fresh));
                }
            }
            list(out)
        }
    }
}

/// Replace hole atoms by their assignments (holes are never bound).
pub fn fill(sexp: &Sexp, assigned: &HashMap<String, Sexp>) -> Sexp {
    match sexp {
        Sexp::Atom(name) => match assigned.get(name) {
            Some(value) => fill(value, assigned),
            None => sexp.clone(),
        },
        Sexp::List(items) => list(items.iter().map(|item| fill(item, assigned)).collect()),
    }
}

/// First-order matching of `pattern` against `term`; `metas` are the pattern
/// variables. Binders are compared up to renaming.
pub fn matches(
    pattern: &Sexp,
    term: &Sexp,
    metas: &[String],
    out: &mut HashMap<String, Sexp>,
) -> bool {
    match_canon(&canon(pattern), &canon(term), metas, out)
}

fn match_canon(
    pattern: &Sexp,
    term: &Sexp,
    metas: &[String],
    out: &mut HashMap<String, Sexp>,
) -> bool {
    if let Sexp::Atom(name) = pattern
        && metas.iter().any(|meta| meta == name)
    {
        if let Some(bound) = out.get(name) {
            return same(bound, term);
        }
        out.insert(name.clone(), term.clone());
        return true;
    }
    match (pattern, term) {
        (Sexp::Atom(x), Sexp::Atom(y)) => x == y,
        (Sexp::List(x), Sexp::List(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, t)| match_canon(p, t, metas, out))
        }
        _ => false,
    }
}

/// A library declaration as the engine sees it.
#[derive(Clone)]
pub struct Def {
    pub ty: Sexp,
    pub body: Option<Sexp>,
}

const FORMERS: &[&str] = &[
    "pi",
    "sigma",
    "path",
    "U",
    "Bool",
    "Nat",
    "Two",
    "Empty",
    "text",
    "ext",
    "hom",
    "le",
    "glue-type",
];

/// The head and arguments of an application `(f a …)` or `(app f a)`.
fn spine(sexp: &Sexp) -> Option<(String, Vec<Sexp>)> {
    match sexp {
        Sexp::Atom(name) => Some((name.clone(), Vec::new())),
        Sexp::List(items) => {
            let first = as_atom(items.first()?)?;
            if first == "app" && items.len() == 3 {
                let (head, mut args) = spine(&items[1])?;
                args.push(items[2].clone());
                return Some((head, args));
            }
            Some((first.to_owned(), items[1..].to_vec()))
        }
    }
}

/// Unfold global definitions at the head until a type former shows.
pub fn whnf(sexp: &Sexp, defs: &HashMap<String, Def>, fresh: &mut Fresh) -> Sexp {
    let mut current = sexp.clone();
    for _ in 0..64 {
        if head(&current).is_some_and(|h| FORMERS.contains(&h)) {
            return current;
        }
        let Some((name, args)) = spine(&current) else {
            return current;
        };
        let Some(Def {
            body: Some(body), ..
        }) = defs.get(&name)
        else {
            return current;
        };
        let mut value = body.clone();
        let mut rest = args.into_iter();
        let mut leftover = Vec::new();
        for arg in rest.by_ref() {
            if head(&value) == Some("lam") {
                let parts = items(&value);
                let bound = binder_name(&parts[1]).unwrap_or_default().to_owned();
                value = subst(&parts[2], &bound, &arg, fresh);
            } else {
                leftover.push(arg);
                break;
            }
        }
        leftover.extend(rest);
        current = if leftover.is_empty() {
            value
        } else {
            let mut applied = value;
            for arg in leftover {
                applied = form("app", vec![applied, arg]);
            }
            applied
        };
    }
    current
}
