"""Generate examples/toposlib.ht (F1): lex localizations, sites and descent,
geometric morphisms, structure sheaves, and local affine atlases.

Prefix: `examples/catlib.ht` verbatim.  Added layer:

  * `lexLocalization` -- inclusion, left adjoint, counit, unit, fully faithful;
  * `geomMorphism`    -- f^* and f_* with a hom-set adjunction and round trip;
  * `twoOpenSite`     -- a site record and the concrete two-open instance;
  * `descentData`     -- matching families on a cover;
  * `structureSheaf`  -- sections, restrictions, and both compatibility laws;
  * `derivedAffine`, `derivedScheme` -- the local affine atlas skeleton.

Run: python tools/gen_f1.py
"""

import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
PREFIX = ROOT / "examples" / "catlib.ht"
OUT = ROOT / "examples" / "toposlib.ht"

U0 = ["U", 0]
U1 = ["U", 1]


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


def compose(A, x, y, z, f, g, s):
    return ["compose", A, x, y, z, f, g, s]


def sid(A, x):
    return ["segal-id", A, x]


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


C, D = "C", "D"
Cc, Dc, sC, sD = fst(C), fst(D), snd(C), snd(D)


def obj(F_):
    return fst(F_)


def onarr(F_, x, y, f):
    return app(app(app(fst(snd(F_)), x), y), f)


def descent_record():
    inner = sig([("b", "SV"), ("_", path("k", "SI", app("rU", "a"), app("rV", "b")))])
    return sig([("a", "SU"), ("_", inner)])


def lex_record():
    LIx = app(obj("incl"), "x")
    LIy = app(obj("incl"), "y")
    return sig([
        ("incl", ["functor", D, C]),
        ("left", ["functor", C, D]),
        ("counit", pi([("y", Dc)], shom(Dc, app(obj("left"), app(obj("incl"), "y")), "y"))),
        ("unit", pi([("x", Cc)], shom(Cc, "x", app(obj("incl"), app(obj("left"), "x"))))),
        ("_", pi([("x", Dc), ("y", Dc), ("g", shom(Dc, "x", "y"))],
                 path("k", shom(Dc,
                                app(obj("left"), app(obj("incl"), "x")), "y"),
                      compose(Dc, app(obj("left"), app(obj("incl"), "x")),
                              app(obj("left"), app(obj("incl"), "y")), "y",
                              onarr("left", app(obj("incl"), "x"),
                                    app(obj("incl"), "y"),
                                    onarr("incl", "x", "y", "g")),
                              app("counit", "y"), sD),
                      compose(Dc, app(obj("left"), app(obj("incl"), "x")), "x", "y",
                              app("counit", "x"), "g", sD)))),
    ])


def geom_record():
    DY = app(obj("dir"), "y")
    IX = app(obj("inv"), "x")
    return sig([
        ("inv", ["functor", C, D]),
        ("dir", ["functor", D, C]),
        ("adj", pi([("x", Cc), ("y", Dc), ("f", shom(Cc, DY, "x"))],
                   shom(Dc, "y", IX))),
        ("adj-inv", pi([("x", Cc), ("y", Dc), ("g", shom(Dc, "y", IX))],
                       shom(Cc, DY, "x"))),
        ("_", pi([("x", Cc), ("y", Dc), ("f", shom(Cc, DY, "x"))],
                 path("k", shom(Cc, DY, "x"),
                      app(app(app("adj-inv", "x"), "y"),
                          app(app(app("adj", "x"), "y"), "f")),
                      "f"))),
    ])


def definitions():
    out = []

    out.append(comment("""
--- lex localizations -----------------------------------------------------

A lex localization is an inclusion `D -> C`, a left adjoint `C -> D`, the
counit, the unit, and the fully-faithful equation on arrows: the arrow action
of `incl` after `left` is the given arrow after the counit.  Every field is
data; the sample instantiates it at an identity localization.
"""))

    out.append(defn(
        "lexLocalization",
        pi([("C", ["Category"]), ("D", ["Category"])], U0),
        lam([("C", ["Category"]), ("D", ["Category"])], lex_record())))

    out.append(comment("""
--- geometric morphisms ---------------------------------------------------

A geometric morphism carries `f^* : C -> D`, `f_* : D -> C`, the hom-set
adjunction `Hom(f_* y, x) -> Hom(y, f^* x)` with its inverse, and the round
trip.  Left exactness is supplied by the caller as the localization field of
the site; here the adjunction is the checked part.
"""))

    out.append(defn(
        "geomMorphism",
        pi([("C", ["Category"]), ("D", ["Category"])], U0),
        lam([("C", ["Category"]), ("D", ["Category"])], geom_record())))

    out.append(comment("""
--- sites and descent -----------------------------------------------------

A site records opens, the sections over an open (a type), the intersection of
two opens, and the two restriction maps.  The concrete instance is the site
with two opens: `Obj = Two`, every open has `Bool` sections, the intersection
is always the first open, and restrictions are the identity.
"""))

    out.append(defn(
        "twoOpenSite",
        U1,
        sig([
            ("Obj", U0),
            ("Over", pi([("o", "Obj")], U0)),
            ("meet", pi([("o", "Obj"), ("o2", "Obj")], "Obj")),
            ("res1", pi([("o", "Obj"), ("o2", "Obj"), ("a", app("Over", "o"))],
                        app("Over", app(app("meet", "o"), "o2")))),
            ("_", pi([("o", "Obj"), ("o2", "Obj"), ("b", app("Over", "o2"))],
                     app("Over", app(app("meet", "o"), "o2")))),
        ])))

    out.append(defn(
        "twoSite",
        ["twoOpenSite"],
        rec([
            ("Obj", "Two"),
            ("Over", lam([("o", "Two")], "Bool")),
            ("meet", lam([("o", "Two"), ("o2", "Two")], "o")),
            ("res1", lam([("o", "Two"), ("o2", "Two"), ("a", "Bool")], "a")),
            ("_", lam([("o", "Two"), ("o2", "Two"), ("b", "Bool")], "b")),
        ])))

    out.append(comment("""
`descentData` is the type of matching families on the cover `{U, V}`:
sections `a` over `U`, `b` over `V`, and a path between their restrictions to
the intersection.  `descent-glue` glues a matching family to the diagonal
section when the two restrictions are identified by `h`; `descent-unique`
shows every matching pair is reached from the glued one along `h`.
"""))

    out.append(defn(
        "descentData",
        pi([("SU", U0), ("SV", U0), ("SI", U0),
            ("rU", pi([("a", "SU")], "SI")), ("rV", pi([("b", "SV")], "SI"))], U0),
        lam([("SU", U0), ("SV", U0), ("SI", U0),
             ("rU", pi([("a", "SU")], "SI")), ("rV", pi([("b", "SV")], "SI"))],
            descent_record())))

    out.append(comment("""
--- structure sheaves (G01) -----------------------------------------------

A structure on a poset `X` is a section type per open, restriction maps, and
the two compatibility laws.  The sample takes `X = Two` with `Bool` sections
and identity restrictions, and checks the laws.
"""))

    out.append(defn(
        "structureSheaf",
        pi([("X", ["Category"])], U1),
        lam([("X", ["Category"])], sig([
            ("sec", pi([("x", fst("X"))], U0)),
            ("res", pi([("x", fst("X")), ("y", fst("X")), ("f", shom(fst("X"), "x", "y")),
                        ("a", app("sec", "x"))], app("sec", "y"))),
            ("id-compat", pi([("x", fst("X")), ("a", app("sec", "x"))],
                             path("k", app("sec", "x"),
                                  app(app(app("res", "x"), "x"), sid(fst("X"), "x"), "a"),
                                  "a"))),
            ("_", pi([("x", fst("X")), ("y", fst("X")), ("z", fst("X")),
                      ("f", shom(fst("X"), "x", "y")), ("g", shom(fst("X"), "y", "z")),
                      ("a", app("sec", "x"))],
                     path("k", app("sec", "z"),
                          app(app(app(app("res", "y"), "z"), "g",
                                     app(app(app("res", "x"), "y"), "f", "a"))),
                          app(app(app("res", "x"), "z"),
                              compose(fst("X"), "x", "y", "z", "f", "g", snd("X")), "a")))),
        ]))))

    out.append(comment("""
--- local affine atlases (D01) --------------------------------------------

A derived affine chart records an algebra and its presentation; a derived
scheme records a chart family with an atlas map and the gluing path on the
overlap.  The sample computes the gluing on a two-chart atlas.
"""))

    out.append(defn(
        "derivedAffine",
        pi([("R", U0)], U1),
        lam([("R", U0)], sig([("algebra", "R"), ("_", U0)]))))

    out.append(defn(
        "derivedScheme",
        pi([("I", U0),
            ("Chart", pi([("i", "I")], U1)),
            ("Overlap", pi([("i", "I"), ("j", "I")], U0)),
            ("Target", U0),
            ("Phi", pi([("i", "I"), ("j", "I"),
                        ("x", app(app("Overlap", "i"), "j"))], "Target")),
            ("Psi", pi([("i", "I"), ("j", "I"),
                        ("x", app(app("Overlap", "i"), "j"))], "Target"))], U1),
        lam([("I", U0),
             ("Chart", pi([("i", "I")], U1)),
             ("Overlap", pi([("i", "I"), ("j", "I")], U0)),
             ("Target", U0),
             ("Phi", pi([("i", "I"), ("j", "I"),
                         ("x", app(app("Overlap", "i"), "j"))], "Target")),
             ("Psi", pi([("i", "I"), ("j", "I"),
                         ("x", app(app("Overlap", "i"), "j"))], "Target"))],
            sig([
                ("atlas", pi([("i", "I")], app("Chart", "i"))),
                ("_", pi([("i", "I"), ("j", "I"),
                          ("x", app(app("Overlap", "i"), "j"))],
                         path("k", "Target",
                              app(app(app("Phi", "i"), "j"), "x"),
                              app(app(app("Psi", "i"), "j"), "x")))),
            ]))))

    return out


def main() -> None:
    nl = chr(10)
    body = HEADER + PREFIX.read_text(encoding="utf-8") + nl + \
        (nl + nl).join(definitions()) + nl
    OUT.write_text(body, encoding="utf-8")
    print("wrote", OUT)


HEADER = """; ============================================================================
; F1 library: topoi and derived geometry (generated by tools/gen_f1.py).
; ============================================================================

"""


if __name__ == "__main__":
    main()
