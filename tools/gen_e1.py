"""Generate examples/catlib.ht (E1): the category-theory library.

Prefix: `examples/bridge.ht` verbatim.  Added layer:

  * `Category`, `functor`, `identity-functor`, `const-functor`, `nat`,
    `nat-identity`, `nat-square` (the canonical 2-simplex of a functor square);
  * type-valued presheaves: `preSheaf`, `representable`, `preNat`;
  * Yoneda: `yoneda-forward`, `yoneda-backward`, both pointwise round trips;
  * finite limits, type-theoretic reading: `prod`, `prod-map`, `prod-beta-*`,
    `prod-eta`, `pb`, `pb-map`, `pb-beta-*`, `pb-eta`;
  * `accessible` as recorded data (skeleton for F1).

Run: python tools/gen_e1.py
"""

import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
PREFIX = ROOT / "examples" / "bridge.ht"
OUT = ROOT / "examples" / "catlib.ht"

U0 = ["U", 0]
U1 = ["U", 1]


# --------------------------------------------------------------------------
# S-expression helpers
# --------------------------------------------------------------------------

def S(x):
    if isinstance(x, list):
        return "[]" if not x else "(" + " ".join(S(y) for y in x) + ")"
    return str(x)


def app(f, *args):
    for a in args:
        f = ["app", f, a]
    return f


def pi(params, body):
    for name, ty in reversed(params):
        body = ["pi", [name, ty], body]
    return body


def lam(params, body):
    for name, _ in reversed(params):
        body = ["lam", [name], body]
    return body


def sig(fields):
    ty = fields[-1][1]
    for name, t in reversed(fields[:-1]):
        ty = ["sigma", [name, t], ty]
    return ty


def rec(fields):
    """Record *term*: nested pairs, last entry is the tail term."""
    fields = [f[1] if isinstance(f, tuple) else f for f in fields]
    term = fields[-1]
    for t in reversed(fields[:-1]):
        term = ["pair", t, term]
    return term


def path(k, ty, a, b):
    return ["path", [k], ty, a, b]


def plam(k, body):
    return ["plam", [k], body]


def papp(p, d):
    return ["papp", p, d]


def fst(t):
    return ["fst", t]


def snd(t):
    return ["snd", t]


def pair(a, b):
    return ["pair", a, b]


def shom(A, x, y):
    return ["shom", A, x, y]


def shom2(A, x, y, z, f, g, h):
    return ["shom2", A, x, y, z, f, g, h]


def compose(A, x, y, z, f, g, s):
    return ["compose", A, x, y, z, f, g, s]


def sid(A, x):
    return ["segal-id", A, x]


def iscomp(A, s, x, y, z, f, g):
    return ["iscomp", A, s, x, y, z, f, g]


def unit_left(A, s, x, y, f):
    return ["segal-unit-left", A, s, x, y, f]


def unit_right(A, s, x, y, f):
    return ["segal-unit-right", A, s, x, y, f]


def assoc(A, s, w, x, y, z, f, g, h):
    return ["segal-associativity", A, s, w, x, y, z, f, g, h]


def sym(T, x, y, p):
    return ["sym", T, x, y, p]


def concat(T, x, y, z, p, q):
    return ["concat", T, x, y, z, p, q]


def defn(name, ty, body):
    return "(def " + name + " " + S(ty) + "\n  " + S(body) + ")"


def comment(text):
    return "\n".join("; " + line if line else ";"
                     for line in text.strip("\n").split("\n"))


C, D, F, G = "C", "D", "F", "G"
Cc, Dc = fst(C), fst(D)
sC, sD = snd(C), snd(D)


def obj(F_):
    return fst(F_)


def act(F_, x, y, f):
    return app(app(app(fst(snd(F_)), x), y), f)


def pres_id(F_):
    return fst(snd(snd(F_)))


def comp_law(F_):
    return snd(snd(snd(F_)))


def functor_record():
    return sig([
        ("on-obj", pi([("x", Cc)], Dc)),
        ("on-arr", pi([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
                      shom(Dc, app("on-obj", "x"), app("on-obj", "y")))),
        ("pres-id", pi([("x", Cc)],
                       path("k", shom(Dc, app("on-obj", "x"), app("on-obj", "x")),
                            app("on-arr", "x", "x", sid(Cc, "x")),
                            sid(Dc, app("on-obj", "x"))))),
        ("_", pi([("x", Cc), ("y", Cc), ("z", Cc),
                  ("f", shom(Cc, "x", "y")), ("g", shom(Cc, "y", "z"))],
                 path("k", shom(Dc, app("on-obj", "x"), app("on-obj", "z")),
                      app("on-arr", "x", "z",
                          compose(Cc, "x", "y", "z", "f", "g", sC)),
                      compose(Dc, app("on-obj", "x"), app("on-obj", "y"),
                              app("on-obj", "z"),
                              app("on-arr", "x", "y", "f"),
                              app("on-arr", "y", "z", "g"), sD)))),
    ])


def nat_record():
    return sig([
        ("comp", pi([("x", Cc)], shom(Dc, app(obj(F), "x"), app(obj(G), "x")))),
        ("_", pi([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
                 path("k", shom(Dc, app(obj(F), "x"), app(obj(G), "y")),
                      compose(Dc, app(obj(F), "x"), app(obj(F), "y"), app(obj(G), "y"),
                              act(F, "x", "y", "f"), app("comp", "y"), sD),
                      compose(Dc, app(obj(F), "x"), app(obj(G), "x"), app(obj(G), "y"),
                              app("comp", "x"), act(G, "x", "y", "f"), sD)))),
    ])


def presheaf_record():
    return sig([
        ("obj", pi([("x", Cc)], U0)),
        ("act", pi([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y")),
                    ("a", app("obj", "y"))], app("obj", "x"))),
        ("pres-id", pi([("x", Cc), ("a", app("obj", "x"))],
                       path("k", app("obj", "x"),
                            app(app(app("act", "x"), "x"), sid(Cc, "x"), "a"),
                            "a"))),
        ("_", pi([("x", Cc), ("y", Cc), ("z", Cc),
                  ("f", shom(Cc, "x", "y")), ("g", shom(Cc, "y", "z")),
                  ("a", app("obj", "z"))],
                 path("k", app("obj", "x"),
                      app(app(app("act", "x"), "z"),
                          compose(Cc, "x", "y", "z", "f", "g", sC), "a"),
                      app(app(app("act", "x"), "y"), "f",
                          app(app(app("act", "y"), "z"), "g", "a"))))),
    ])


def prenat_record():
    P, Q = "P", "Q"

    def P_obj(x):
        return app(fst(P), x)

    def Q_obj(x):
        return app(fst(Q), x)

    def P_act(x, y, f, a):
        return app(app(app(app(fst(snd(P)), x), y), f), a)

    def Q_act(x, y, f, a):
        return app(app(app(app(fst(snd(Q)), x), y), f), a)

    def comp(x, a):
        return app(app("comp", x), a)

    return sig([
        ("comp", pi([("x", Cc)], pi([("a", P_obj("x"))], Q_obj("x")))),
        ("_", pi([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y")),
                  ("a", P_obj("y"))],
                 path("k", Q_obj("x"),
                      Q_act("x", "y", "f", comp("y", "a")),
                      comp("x", P_act("x", "y", "f", "a"))))),
    ])


def pb_record():
    inner = sig([("b", "B"), ("_", path("k", "K", app("f", "a"), app("g", "b")))])
    return sig([("a", "A"), ("_", inner)])


def definitions():
    out = []

    out.append(comment("""
--- categories, functors, natural transformations -------------------------

A category is a carrier type with a Segal structure.  A functor is a record:
object map, arrow map, preservation of identities and of composition.  A natural
transformation is a component family together with the naturality square,
stated as the path between the two composites; `nat-square` gives the
shape-layer 2-simplex whose diagonal is the composite `F(f)` then `alpha_y`.
"""))

    out.append(defn("Category", U1, sig([("C", U0), ("_", ["is-segal", "C"])])))

    out.append(defn(
        "functor",
        pi([("C", ["Category"]), ("D", ["Category"])], U0),
        lam([("C", ["Category"]), ("D", ["Category"])], functor_record())))

    out.append(defn(
        "nat",
        pi([("C", ["Category"]), ("D", ["Category"]),
            ("F", ["functor", C, D]), ("G", ["functor", C, D])], U0),
        lam([("C", ["Category"]), ("D", ["Category"]),
             ("F", ["functor", C, D]), ("G", ["functor", C, D])], nat_record())))

    out.append(defn(
        "identity-functor",
        pi([("C", ["Category"])], ["functor", C, C]),
        lam([("C", ["Category"])], rec([
            ("on-obj", lam([("x", Cc)], "x")),
            ("on-arr", lam([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))], "f")),
            ("pres-id", lam([("x", Cc)], plam("k", sid(Cc, "x")))),
            ("_", lam([("x", Cc), ("y", Cc), ("z", Cc), ("f", shom(Cc, "x", "y")),
                       ("g", shom(Cc, "y", "z"))],
                      plam("k", compose(Cc, "x", "y", "z", "f", "g", sC)))),
        ]))))

    d = "d"
    out.append(defn(
        "const-functor",
        pi([("C", ["Category"]), ("D", ["Category"]), (d, Dc)], ["functor", C, D]),
        lam([("C", ["Category"]), ("D", ["Category"]), (d, Dc)], rec([
            ("on-obj", lam([("x", Cc)], d)),
            ("on-arr", lam([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
                           sid(Dc, d))),
            ("pres-id", lam([("x", Cc)], plam("k", sid(Dc, d)))),
            ("_", lam([("x", Cc), ("y", Cc), ("z", Cc), ("f", shom(Cc, "x", "y")),
                       ("g", shom(Cc, "y", "z"))],
                      plam("k", papp(
                          sym(shom(Dc, d, d),
                              compose(Dc, d, d, d, sid(Dc, d), sid(Dc, d), sD),
                              sid(Dc, d),
                              unit_left(Dc, sD, d, d, sid(Dc, d))), "k")))),
        ]))))

    out.append(defn(
        "nat-identity",
        pi([("C", ["Category"])],
           ["nat", C, C, app("identity-functor", C), app("identity-functor", C)]),
        lam([("C", ["Category"])], rec([
            ("comp", lam([("x", Cc)], sid(Cc, "x"))),
            ("_", lam([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
                      concat(shom(Cc, "x", "y"),
                             compose(Cc, "x", "y", "y", "f", sid(Cc, "y"), sC),
                             "f",
                             compose(Cc, "x", "x", "y", sid(Cc, "x"), "f", sC),
                             unit_right(Cc, sC, "x", "y", "f"),
                             sym(shom(Cc, "x", "y"),
                                 compose(Cc, "x", "x", "y", sid(Cc, "x"), "f", sC),
                                 "f",
                                 unit_left(Cc, sC, "x", "y", "f"))))),
        ]))))

    out.append(defn(
        "nat-square",
        pi([("C", ["Category"]), ("D", ["Category"]),
            ("F", ["functor", C, D]), ("G", ["functor", C, D]),
            ("al", ["nat", C, D, F, G]),
            ("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
           shom2(Dc, app(obj(F), "x"), app(obj(F), "y"), app(obj(G), "y"),
                 act(F, "x", "y", "f"), app(fst("al"), "y"),
                 compose(Dc, app(obj(F), "x"), app(obj(F), "y"), app(obj(G), "y"),
                         act(F, "x", "y", "f"), app(fst("al"), "y"), sD))),
        lam([("C", ["Category"]), ("D", ["Category"]),
             ("F", ["functor", C, D]), ("G", ["functor", C, D]),
             ("al", ["nat", C, D, F, G]),
             ("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
            iscomp(Dc, sD, app(obj(F), "x"), app(obj(F), "y"), app(obj(G), "y"),
                   act(F, "x", "y", "f"), app(fst("al"), "y")))))

    out.append(comment("""
--- type-valued presheaves and Yoneda -------------------------------------

A presheaf is a functor into types, recorded directly: an object family, a
contravariant action, and the two laws.  The representable presheaf at `x0`
sends `y` to `shom y x0`; its laws are exactly the unit law and associativity
of the Segal structure, which is why Yoneda closes here.
"""))

    out.append(defn(
        "preSheaf",
        pi([("C", ["Category"])], U1),
        lam([("C", ["Category"])], presheaf_record())))

    out.append(defn(
        "representable",
        pi([("C", ["Category"]), ("x0", Cc)], ["preSheaf", C]),
        lam([("C", ["Category"]), ("x0", Cc)], rec([
            ("obj", lam([("y", Cc)], shom(Cc, "y", "x0"))),
            ("act", lam([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y")),
                         ("a", shom(Cc, "y", "x0"))],
                        compose(Cc, "x", "y", "x0", "f", "a", sC))),
            ("pres-id", lam([("x", Cc), ("a", shom(Cc, "x", "x0"))],
                            unit_left(Cc, sC, "x", "x0", "a"))),
            ("_", lam([("x", Cc), ("y", Cc), ("z", Cc),
                       ("f", shom(Cc, "x", "y")), ("g", shom(Cc, "y", "z")),
                       ("a", shom(Cc, "z", "x0"))],
                      assoc(Cc, sC, "x", "y", "z", "x0", "f", "g", "a"))),
        ]))))

    out.append(defn(
        "preNat",
        pi([("C", ["Category"]), ("P", ["preSheaf", C]), ("Q", ["preSheaf", C])], U0),
        lam([("C", ["Category"]), ("P", ["preSheaf", C]), ("Q", ["preSheaf", C])],
            prenat_record())))

    out.append(defn(
        "yoneda-forward",
        pi([("C", ["Category"]), ("Fe", ["preSheaf", C]), ("x0", Cc),
            ("al", ["preNat", C, app("representable", C, "x0"), "Fe"])],
           app(fst("Fe"), "x0")),
        lam([("C", ["Category"]), ("Fe", ["preSheaf", C]), ("x0", Cc),
             ("al", ["preNat", C, app("representable", C, "x0"), "Fe"])],
            app(app(fst("al"), "x0"), sid(Cc, "x0")))))

    out.append(defn(
        "yoneda-backward",
        pi([("C", ["Category"]), ("Fe", ["preSheaf", C]), ("x0", Cc),
            ("a", app(fst("Fe"), "x0"))],
           ["preNat", C, app("representable", C, "x0"), "Fe"]),
        lam([("C", ["Category"]), ("Fe", ["preSheaf", C]), ("x0", Cc),
             ("a", app(fst("Fe"), "x0"))], rec([
            ("comp", lam([("y", Cc), ("u", shom(Cc, "y", "x0"))],
                         app(app(app(app(fst(snd("Fe")), "y"), "x0"), "u"), "a"))),
            ("_", lam([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y")),
                       ("u", shom(Cc, "y", "x0"))],
                      sym(app(fst("Fe"), "x"),
                          app(app(app(app(fst(snd("Fe")), "x"), "x0"),
                                   compose(Cc, "x", "y", "x0", "f", "u", sC)), "a"),
                          app(app(app(app(fst(snd("Fe")), "x"), "y"), "f"),
                              app(app(app(app(fst(snd("Fe")), "y"), "x0"), "u"), "a")),
                          app(app(app(app(app(app(snd(snd(snd("Fe"))), "x"), "y"),
                                           "x0"), "f"), "u"), "a")))),
        ]))))

    out.append(comment("""
--- Yoneda round trips ----------------------------------------------------

Backward then forward: `F(id)(a)`, which is `a` by the identity law of `F`.
Forward then backward: `F(u)(alpha(id))`, which is `alpha(u)` by naturality
of `alpha` at `(y, x0, u, id)` and the right unit law.
"""))

    Fe = "Fe"
    al = "al"
    y, u = "y", "u"

    out.append(defn(
        "yoneda-round-trip-forward",
        pi([("C", ["Category"]), (Fe, ["preSheaf", C]), ("x0", Cc),
            ("a", app(fst(Fe), "x0"))],
           path("k", app(fst(Fe), "x0"),
                app("yoneda-forward", C, Fe, "x0",
                    app("yoneda-backward", C, Fe, "x0", "a")), "a")),
        lam([("C", ["Category"]), (Fe, ["preSheaf", C]), ("x0", Cc),
             ("a", app(fst(Fe), "x0"))],
            app(app(pres_id(Fe), "x0"), "a"))))

    out.append(defn(
        "yoneda-round-trip-backward",
        pi([("C", ["Category"]), (Fe, ["preSheaf", C]), ("x0", Cc),
            (al, ["preNat", C, app("representable", C, "x0"), Fe]),
            (y, Cc), (u, shom(Cc, y, "x0"))],
           path("k", app(fst(Fe), y),
                app(app(fst(app("yoneda-backward", C, Fe, "x0",
                                app("yoneda-forward", C, Fe, "x0", al))), y), u),
                app(app(fst(al), y), u))),
        lam([("C", ["Category"]), (Fe, ["preSheaf", C]), ("x0", Cc),
             (al, ["preNat", C, app("representable", C, "x0"), Fe]),
             (y, Cc), (u, shom(Cc, y, "x0"))],
            concat(app(fst(Fe), y),
                   app(app(app(app(fst(snd(Fe)), y), "x0"), u),
                       app(app(fst(al), "x0"), sid(Cc, "x0"))),
                   app(app(fst(al), y),
                       compose(Cc, y, "x0", "x0", u, sid(Cc, "x0"), sC)),
                   app(app(fst(al), y), u),
                   app(app(app(app(app(snd(al), y), "x0"), u), sid(Cc, "x0"))),
                   plam("k", app(app(fst(al), y),
                                 papp(unit_right(Cc, sC, y, "x0", u), "k")))))))

    out.append(comment("""
--- binary products and pullbacks (type-theoretic form) -------------------

`prod A B = A x B` with the universal property as currying and its beta/eta
laws; `pb f g = {(a,b) | f a = g b}` with projections, the commuting path, and
the induced map.  All laws are pointwise, since the kernel has no function
extensionality.
"""))

    out.append(defn(
        "prod",
        pi([("A", U0), ("B", U0)], U0),
        lam([("A", U0), ("B", U0)], sig([("x", "A"), ("_", "B")]))))

    pm = lambda Z, A, B, f, g, z: app("prod-map", Z, A, B, f, g, z)
    out.append(defn(
        "prod-map",
        pi([("Z", U0), ("A", U0), ("B", U0),
            ("f", pi([("z", "Z")], "A")), ("g", pi([("z", "Z")], "B")),
            ("z", "Z")], ["prod", "A", "B"]),
        lam([("Z", U0), ("A", U0), ("B", U0),
             ("f", pi([("z", "Z")], "A")), ("g", pi([("z", "Z")], "B")),
             ("z", "Z")], pair(app("f", "z"), app("g", "z")))))

    out.append(defn(
        "prod-beta-fst",
        pi([("Z", U0), ("A", U0), ("B", U0),
            ("f", pi([("z", "Z")], "A")), ("g", pi([("z", "Z")], "B")),
            ("z", "Z")],
           path("k", "A", fst(pm("Z", "A", "B", "f", "g", "z")), app("f", "z"))),
        lam([("Z", U0), ("A", U0), ("B", U0),
             ("f", pi([("z", "Z")], "A")), ("g", pi([("z", "Z")], "B")),
             ("z", "Z")], plam("k", app("f", "z")))))

    out.append(defn(
        "prod-beta-snd",
        pi([("Z", U0), ("A", U0), ("B", U0),
            ("f", pi([("z", "Z")], "A")), ("g", pi([("z", "Z")], "B")),
            ("z", "Z")],
           path("k", "B", snd(pm("Z", "A", "B", "f", "g", "z")), app("g", "z"))),
        lam([("Z", U0), ("A", U0), ("B", U0),
             ("f", pi([("z", "Z")], "A")), ("g", pi([("z", "Z")], "B")),
             ("z", "Z")], plam("k", app("g", "z")))))

    out.append(defn(
        "prod-eta",
        pi([("Z", U0), ("A", U0), ("B", U0),
            ("h", pi([("z", "Z")], ["prod", "A", "B"])), ("z", "Z")],
           path("k", ["prod", "A", "B"],
                pm("Z", "A", "B",
                   lam([("z", "Z")], fst(app("h", "z"))),
                   lam([("z", "Z")], snd(app("h", "z"))), "z"),
                app("h", "z"))),
        lam([("Z", U0), ("A", U0), ("B", U0),
             ("h", pi([("z", "Z")], ["prod", "A", "B"])), ("z", "Z")],
            plam("k", app("h", "z")))))

    out.append(defn(
        "pb",
        pi([("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K"))], U0),
        lam([("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K"))],
            pb_record())))

    P = lambda A, B, K, f, g: ["pb", A, B, K, f, g]
    out.append(defn(
        "pb-p1",
        pi([("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
            ("p", P("A", "B", "K", "f", "g"))], "A"),
        lam([("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
             ("p", P("A", "B", "K", "f", "g"))], fst("p"))))

    out.append(defn(
        "pb-p2",
        pi([("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
            ("p", P("A", "B", "K", "f", "g"))], "B"),
        lam([("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
             ("p", P("A", "B", "K", "f", "g"))], fst(snd("p")))))

    out.append(defn(
        "pb-comm",
        pi([("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
            ("p", P("A", "B", "K", "f", "g"))],
           path("k", "K",
                app("f", app("pb-p1", "A", "B", "K", "f", "g", "p")),
                app("g", app("pb-p2", "A", "B", "K", "f", "g", "p")))),
        lam([("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
             ("p", P("A", "B", "K", "f", "g"))], snd(snd("p")))))

    out.append(defn(
        "pb-map",
        pi([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
            ("h", pi([("z", "Z")], "A")), ("k", pi([("z", "Z")], "B")),
            ("eq", pi([("z", "Z")],
                      path("k9", "K", app("f", app("h", "z")),
                           app("g", app("k", "z"))))),
            ("z", "Z")], P("A", "B", "K", "f", "g")),
        lam([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
             ("h", pi([("z", "Z")], "A")), ("k", pi([("z", "Z")], "B")),
             ("eq", pi([("z", "Z")],
                       path("k9", "K", app("f", app("h", "z")),
                            app("g", app("k", "z"))))),
             ("z", "Z")],
            pair(app("h", "z"), pair(app("k", "z"), app("eq", "z"))))))

    pbm = lambda Z, A, B, K, f, g, h, k, eq, z: app(
        "pb-map", Z, A, B, K, f, g, h, k, eq, z)

    for name, proj, target in [("pb-beta-p1", "pb-p1", "A"),
                               ("pb-beta-p2", "pb-p2", "B")]:
        out.append(defn(
            name,
            pi([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
                ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
                ("h", pi([("z", "Z")], "A")), ("k", pi([("z", "Z")], "B")),
                ("eq", pi([("z", "Z")],
                          path("k9", "K", app("f", app("h", "z")),
                               app("g", app("k", "z"))))),
                ("z", "Z")],
               path("k", target,
                    app(proj, "A", "B", "K", "f", "g",
                        pbm("Z", "A", "B", "K", "f", "g", "h", "k", "eq", "z")),
                    app("h" if proj == "pb-p1" else "k", "z"))),
            lam([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
                 ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
                 ("h", pi([("z", "Z")], "A")), ("k", pi([("z", "Z")], "B")),
                 ("eq", pi([("z", "Z")],
                           path("k9", "K", app("f", app("h", "z")),
                                app("g", app("k", "z"))))),
                 ("z", "Z")],
                plam("k", app("h" if proj == "pb-p1" else "k", "z")))))

    out.append(defn(
        "pb-beta-comm",
        pi([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
            ("h", pi([("z", "Z")], "A")), ("k", pi([("z", "Z")], "B")),
            ("eq", pi([("z", "Z")],
                      path("k9", "K", app("f", app("h", "z")),
                           app("g", app("k", "z"))))),
            ("z", "Z")],
           path("k", "K",
                app("f", app("pb-p1", "A", "B", "K", "f", "g",
                             pbm("Z", "A", "B", "K", "f", "g", "h", "k", "eq", "z"))),
                app("g", app("pb-p2", "A", "B", "K", "f", "g",
                             pbm("Z", "A", "B", "K", "f", "g", "h", "k", "eq", "z"))))),
        lam([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
             ("h", pi([("z", "Z")], "A")), ("k", pi([("z", "Z")], "B")),
             ("eq", pi([("z", "Z")],
                       path("k9", "K", app("f", app("h", "z")),
                            app("g", app("k", "z"))))),
             ("z", "Z")],
            app("eq", "z"))))

    out.append(defn(
        "pb-eta",
        pi([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
            ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
            ("q", pi([("z", "Z")], P("A", "B", "K", "f", "g"))), ("z", "Z")],
           path("k", P("A", "B", "K", "f", "g"),
                pbm("Z", "A", "B", "K", "f", "g",
                    lam([("z", "Z")], app("pb-p1", "A", "B", "K", "f", "g", app("q", "z"))),
                    lam([("z", "Z")], app("pb-p2", "A", "B", "K", "f", "g", app("q", "z"))),
                    lam([("z", "Z")], app("pb-comm", "A", "B", "K", "f", "g", app("q", "z"))),
                    "z"),
                app("q", "z"))),
        lam([("Z", U0), ("A", U0), ("B", U0), ("K", U0),
             ("f", pi([("x", "A")], "K")), ("g", pi([("y", "B")], "K")),
             ("q", pi([("z", "Z")], P("A", "B", "K", "f", "g"))), ("z", "Z")],
            plam("k", app("q", "z")))))

    out.append(comment("""
--- accessibility evidence (data for F1) ----------------------------------

`accessible C` is recorded data, not a property: a generating shape, a
covering of the objects, and the induced map on arrows.  F1 consumes the
record; nothing here asserts that the map is an equivalence.
"""))

    out.append(defn(
        "accessible",
        pi([("C", ["Category"])], U1),
        lam([("C", ["Category"])], sig([
            ("shape", U0),
            ("covers", pi([("x", Cc)], "shape")),
            ("_", pi([("x", Cc), ("y", Cc), ("f", shom(Cc, "x", "y"))],
                     shom("shape", app("covers", "x"), app("covers", "y")))),
        ]))))

    return out


def main() -> None:
    prefix = PREFIX.read_text(encoding="utf-8")
    nl = chr(10)
    body = HEADER + prefix + nl + (nl + nl).join(definitions()) + nl
    OUT.write_text(body, encoding="utf-8")
    print("wrote", OUT)


HEADER = """; ============================================================================
; E1 category-theory library (generated by tools/gen_e1.py; do not edit).
; ============================================================================

"""


if __name__ == "__main__":
    main()
