#!/usr/bin/env python3
"""Generate the `isEquiv ua` section of `examples/ua-two-sided.ht`.

`iso-fiber-path` is Cubical Agda's `lemIso` (Cubical.Foundations.Isomorphism):
the cubes fill0, fill1, fill2, p, sq and sq1, written out as explicit `comp`s.
The `fill` sugar is not used because it substitutes `k ∧ j` into the faces of
nested composites; here a face `r = e` on a compound dimension `r` is expanded
into a formula over variables instead. A wall whose face is `top` is replaced by
its value at the end of the composite, and a `bot` wall is dropped; both are
definitional (KN.3), so the generated terms are only smaller, not different.

Usage: python tools/gen_iso.py > fragment.ht
"""

import itertools

_fresh = itertools.count()


def fresh(prefix):
    return f"{prefix}{next(_fresh)}"


# Dimension terms: "d0", "d1", a variable name, ("not", d), ("and", a, b), ("or", a, b).
def dnot(d):
    if d == "d0":
        return "d1"
    if d == "d1":
        return "d0"
    if isinstance(d, tuple) and d[0] == "not":
        return d[1]
    return ("not", d)


def dand(a, b):
    if "d0" in (a, b):
        return "d0"
    if a == "d1":
        return b
    if b == "d1":
        return a
    return ("and", a, b)


def dor(a, b):
    if "d1" in (a, b):
        return "d1"
    if a == "d0":
        return b
    if b == "d0":
        return a
    return ("or", a, b)


def dim(d):
    if isinstance(d, str):
        return d
    if d[0] == "not":
        return f"(dnot {dim(d[1])})"
    return f"(d{d[0]} {dim(d[1])} {dim(d[2])})"


# Faces: "top", "bot", ("eq", var, e), ("and", f, g), ("or", f, g).
def fand(f, g):
    if "bot" in (f, g):
        return "bot"
    if f == "top":
        return g
    if g == "top":
        return f
    return ("and", f, g)


def f_or(f, g):
    if "top" in (f, g):
        return "top"
    if f == "bot":
        return g
    if g == "bot":
        return f
    return ("or", f, g)


def eq(d, e):
    """The face `d = e` for a dimension term `d` and an endpoint `e`."""
    if d in ("d0", "d1"):
        return "top" if (d == "d1") == (e == 1) else "bot"
    if isinstance(d, str):
        return ("eq", d, e)
    if d[0] == "not":
        return eq(d[1], 1 - e)
    meet = d[0] == "and"
    a, b = d[1], d[2]
    # a ∧ b = 1 iff both are 1; a ∧ b = 0 iff either is 0 (dually for ∨).
    if meet == (e == 1):
        return fand(eq(a, e), eq(b, e))
    return f_or(eq(a, e), eq(b, e))


def face(f):
    if f in ("top", "bot"):
        return f"({f})"
    if f[0] == "eq":
        return f"(eq {f[1]} {f[2]})"
    return f"({f[0]} {face(f[1])} {face(f[2])})"


def comp(family, base, walls):
    """`comp (m) family base walls`; `walls` maps the bound name to (face, term) pairs."""
    m = fresh("m")
    kept = []
    for f, term in walls(m):
        if f == "bot":
            continue
        if f == "top":
            # A total wall: the composite is the wall at the end.
            return top_value(walls)
        kept.append((f, term))
    text = "[]"
    for f, term in reversed(kept):
        text = f"(wall {face(f)} {term} {text})"
    return f"(comp ({m}) {family} {base} {text})"


def top_value(walls):
    for f, term in walls("d1"):
        if f == "top":
            return term
    raise AssertionError("no total wall")


# Iso data in scope: X Y f g s t y x0 p0 x1 p1.
def G(z):
    return f"(app g {z})"


def F(z):
    return f"(app f {z})"


def T(x, r):
    return f"(papp (app t {x}) {dim(r)})"


def S(z, r):
    return f"(papp (app s {z}) {dim(r)})"


def PA(p, r):
    return f"(papp {p} {dim(r)})"


def fill_a(x, p, r, k):
    """fill0 / fill1 at i := r, k := k: hfill over k of [r=1 ↦ t x k, r=0 ↦ g y] from g (p ~r)."""
    base = G(PA(p, dnot(r)))
    return comp("X", base, lambda m: [
        (eq(r, 1), T(x, dand(k, m))),
        (eq(r, 0), G("y")),
        (eq(k, 0), base),
    ])


def fill2(r, k):
    """fill2 at i := r, k := k: hfill over k of [r=1 ↦ fill1 k 1, r=0 ↦ fill0 k 1] from g y."""
    return comp("X", G("y"), lambda m: [
        (eq(r, 1), fill_a("x1", "p1", dand(k, m), "d1")),
        (eq(r, 0), fill_a("x0", "p0", dand(k, m), "d1")),
        (eq(k, 0), G("y")),
    ])


def path_p(r):
    return fill2(r, "d1")


def sq(r, c):
    return comp("X", fill2(r, c), lambda n: [
        (eq(r, 1), fill_a("x1", "p1", c, dnot(n))),
        (eq(r, 0), fill_a("x0", "p0", c, dnot(n))),
        (eq(c, 1), T(path_p(r), dnot(n))),
        (eq(c, 0), G("y")),
    ])


def sq1(r, c):
    return comp("Y", F(sq(r, c)), lambda n: [
        (eq(r, 1), S(PA("p1", dnot(c)), n)),
        (eq(r, 0), S(PA("p0", dnot(c)), n)),
        (eq(c, 1), S(F(path_p(r)), n)),
        (eq(c, 0), S("y", n)),
    ])


ISO = """\
    (pi (X (U 0)) (pi (Y (U 1)) (pi (f (pi (x X) Y)) (pi (g (pi (y Y) X))
      (pi (s (pi (y Y) (path (k) Y (app f (app g y)) y)))
        (pi (t (pi (x X) (path (k) X (app g (app f x)) x)))"""

ISO_CLOSE = "))))))"


def main():
    body = f"(plam (i) (pair {path_p('i')} (plam (j) {sq1('i', dnot('j'))})))"
    print(f"""\
(def is-contr1 (pi (A (U 1)) (U 1))
  (lam (A) (sigma (c A) (pi (z A) (path (k) A c z)))))
(def iso-fiber-path
{ISO}
          (pi (y Y) (pi (x0 X) (pi (p0 (path (k) Y (app f x0) y))
            (pi (x1 X) (pi (p1 (path (k) Y (app f x1) y))
              (path (i) (sigma (x X) (path (k) Y (app f x) y)) (pair x0 p0) (pair x1 p1))))))){ISO_CLOSE}
  (lam (X) (lam (Y) (lam (f) (lam (g) (lam (s) (lam (t)
    (lam (y) (lam (x0) (lam (p0) (lam (x1) (lam (p1)
      {body}))))))))))))
(def iso-is-equiv
{ISO}
          (pi (y Y) (is-contr1 (sigma (x X) (path (k) Y (app f x) y)))){ISO_CLOSE}
  (lam (X) (lam (Y) (lam (f) (lam (g) (lam (s) (lam (t) (lam (y)
    (pair (pair (app g y) (app s y))
      (lam (z)
        (iso-fiber-path X Y f g s t y (app g y) (app s y) (fst z) (snd z))))))))))))
(def ua-is-equiv
  (pi (A (U 0)) (pi (B (U 0)) (pi (P (path (i) (U 0) A B))
    (is-contr1 (sigma (e (Equiv A B)) (path (k) (path (i) (U 0) A B) (ua A B e) P))))))
  (lam (A) (lam (B)
    (iso-is-equiv (Equiv A B) (path (i) (U 0) A B)
      (lam (e) (ua A B e)) (lam (P) (path-to-equiv A B P))
      (lam (P) (ua-section A B P)) (lam (e) (path-to-equiv-ua A B e))))))
(def univalence
  (pi (A (U 0)) (pi (B (U 0))
    (sigma (u (pi (e (Equiv A B)) (path (i) (U 0) A B)))
      (pi (P (path (i) (U 0) A B))
        (is-contr1 (sigma (e (Equiv A B)) (path (k) (path (i) (U 0) A B) (app u e) P)))))))
  (lam (A) (lam (B) (pair (lam (e) (ua A B e)) (ua-is-equiv A B)))))""")


if __name__ == "__main__":
    main()
