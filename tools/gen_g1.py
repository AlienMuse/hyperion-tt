"""Generate examples/koszul.ht (G1, part 1): the Koszul pair for Q[t].

The Q[t] Koszul complex `0 -> Q[t] --t--> Q[t] -> Q[t]/(t) -> 0` is recorded
here as a *contractible pair*: a differential `d` and a splitting `s` with the
two laws.  For a finite quotient Q[t]/(t^n) the pair is supplied by the module
structure; the sample instantiates it on `Bool`.  The dual `d*` acts on
functions and inherits both laws.

Run: python tools/gen_g1.py
"""

import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
PREFIX = ROOT / "examples" / "toposlib.ht"
OUT = ROOT / "examples" / "koszul.ht"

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


def path(k, ty, a, b):
    return ["path", [k], ty, a, b]


def plam(k, body):
    return ["plam", [k], body]


def fst(t):
    return ["fst", t]


def snd(t):
    return ["snd", t]


def pair(a, b):
    return ["pair", a, b]


def defn(name, ty, body):
    return "(def " + name + " " + S(ty) + "\n  " + S(body) + ")"


def comment(text):
    return "\n".join("; " + line if line else ";"
                     for line in text.strip("\n").split("\n"))


P = "P"
K0 = fst(P)
K1 = fst(snd(P))
D = fst(snd(snd(P)))
Sv = fst(snd(snd(snd(P))))
DS = fst(snd(snd(snd(snd(P)))))
SD = snd(snd(snd(snd(snd(P)))))


def pair_record():
    return sig([
        ("K0", U0),
        ("K1", U0),
        ("d", pi([("x", "K1")], "K0")),
        ("s", pi([("y", "K0")], "K1")),
        ("ds", pi([("y", "K0")], path("k", "K0", app("d", app("s", "y")), "y"))),
        ("_", pi([("x", "K1")], path("k", "K1", app("s", app("d", "x")), "x"))),
    ])


def body():
    out = []

    out.append(comment("""
--- the Koszul pair of Q[t] -----------------------------------------------

`KoszulPair` records a two-term complex with a chosen contracting splitting:
the differential `d : K1 -> K0`, a section `s : K0 -> K1`, and the two laws
`d (s y) = y`, `s (d x) = x`.  Both laws are paths, supplied by the instance;
nothing is asserted about a particular module here.
"""))

    out.append(defn("KoszulPair", U1, pair_record()))

    out.append(comment("""
The finite instance: on `Bool` the differential and the splitting are both the
identity, the Koszul complex of `Q[t]/(t - 1)`.
"""))

    out.append(defn(
        "bool-koszul",
        ["KoszulPair"],
        pair("Bool", pair("Bool", pair(
            lam([("x", "Bool")], "x"),
            pair(lam([("y", "Bool")], "y"),
                 pair(lam([("y", "Bool")], plam("k", "y")),
                      lam([("x", "Bool")], plam("k", "x")))))))))

    out.append(comment("""
The dual: a linear functional on the cochain complex is precomposed with the
differential.  `koszul-dual` is the transpose, and the two laws of the pair
transport to the transpose.
"""))

    out.append(defn(
        "koszul-dual",
        pi([(P, ["KoszulPair"]), ("R", U0),
            ("f", pi([("y", K0)], "R")), ("x", K1)], "R"),
        lam([(P, ["KoszulPair"]), ("R", U0),
             ("f", pi([("y", K0)], "R")), ("x", K1)],
            app("f", app(D, "x")))))

    out.append(defn(
        "koszul-dual-law",
        pi([(P, ["KoszulPair"]), ("R", U0),
            ("f", pi([("y", K0)], "R")), ("y", K0)],
           path("k", "R",
                app("koszul-dual", P, "R", "f", app(Sv, "y")),
                app("f", "y"))),
        lam([(P, ["KoszulPair"]), ("R", U0),
             ("f", pi([("y", K0)], "R")), ("y", K0)],
            plam("k", app("f", ["papp", app(DS, "y"), "k"])))))

    out.append(comment("""
The joint statement: the differential and its transpose are inverse up to the
two recorded laws, so the deleted complex is contractible exactly when the
pair is.  `koszul-joint` packages the two directions as one record, which is
what U01 consumes.
"""))

    out.append(defn(
        "koszul-joint",
        pi([(P, ["KoszulPair"])],
           sig([
               ("d-section", pi([("y", K0)], path("k", K0, app(D, app(Sv, "y")), "y"))),
               ("_", pi([("x", K1)], path("k", K1, app(Sv, app(D, "x")), "x"))),
           ])),
        lam([(P, ["KoszulPair"])],
            pair(DS, SD))))

    return out


def main() -> None:
    nl = chr(10)
    body_text = HEADER + PREFIX.read_text(encoding="utf-8") + nl + \
        (nl + nl).join(body()) + nl
    OUT.write_text(body_text, encoding="utf-8")
    print("wrote", OUT)


HEADER = """; ============================================================================
; G1 library: the Koszul pair of Q[t] (generated by tools/gen_g1.py).
; ============================================================================

"""


if __name__ == "__main__":
    main()
