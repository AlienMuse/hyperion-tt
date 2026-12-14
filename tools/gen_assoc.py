import io


def S(x):
    if isinstance(x, list):
        return "[]" if not x else "(" + " ".join(S(y) for y in x) + ")"
    return str(x)


def le(a, b):
    return ["tope-le", a, b]


def tor(a, b):
    return ["tope-or", a, b]


def tand(a, b):
    return ["tope-and", a, b]


def app(f, a):
    return ["app", f, a]


def tapp(f, *args):
    return ["text-app", f, *args]


def wall(face, term, rest):
    return ["wall", face, term, rest]


def pis(params, body):
    for name, ty in reversed(params):
        body = ["pi", [name, ty], body]
    return body


def lams(names, body):
    for name in reversed(names):
        body = ["lam", [name], body]
    return body


U = ["U", 0]
Two = "Two"
Bty = ["pi", ["u", Two], "A"]

entries = []


def add(name, ty, body):
    entries.append(["def", name, ty, body])


add("is-contr", pis([("T", U)], U),
    lams(["T"], ["sigma", ["c9", "T"],
                 ["pi", ["y9", "T"], ["path", ["k9"], "T", "c9", "y9"]]]))

shom_body = ["text", ["t"], tor(le("t", "two0"), le("two1", "t")), "A",
             wall(le("t", "two0"), "x", wall(le("two1", "t"), "y", []))]
add("shom", pis([("A", U), ("x", "A"), ("y", "A")], U),
    lams(["A", "x", "y"], shom_body))

walls2 = wall(le("j", "two0"), tapp("f", "i"),
              wall(tand(le("j", "i"), le("i", "j")), tapp("h", "i"),
                   wall(le("two1", "i"), tapp("g", "j"), [])))
shom2_body = ["text", ["i", "j"],
              tor(le("j", "two0"), tor(tand(le("j", "i"), le("i", "j")), le("two1", "i"))),
              "A", walls2]
add("shom2",
    pis([("A", U), ("x", "A"), ("y", "A"), ("z", "A"),
         ("f", ["shom", "A", "x", "y"]), ("g", ["shom", "A", "y", "z"]),
         ("h", ["shom", "A", "x", "z"])], U),
    lams(["A", "x", "y", "z", "f", "g", "h"], shom2_body))

comp_sigma = ["sigma", ["h9", ["shom", "A", "x", "z"]],
              ["shom2", "A", "x", "y", "z", "f", "g", "h9"]]
segal_body = pis([("x", "A"), ("y", "A"), ("z", "A"),
                  ("f", ["shom", "A", "x", "y"]), ("g", ["shom", "A", "y", "z"])],
                 ["sigma", ["c9", comp_sigma],
                  ["pi", ["y9", comp_sigma], ["path", ["k9"], comp_sigma, "c9", "y9"]]])
add("is-segal", pis([("A", U)], U), lams(["A"], segal_body))

compose_call = ["fst", ["fst", app(app(app(app(app("s", "x"), "y"), "z"), "f"), "g")]]
add("compose",
    pis([("A", U), ("x", "A"), ("y", "A"), ("z", "A"),
         ("f", ["shom", "A", "x", "y"]), ("g", ["shom", "A", "y", "z"]),
         ("s", ["is-segal", "A"])], ["shom", "A", "x", "z"]),
    lams(["A", "x", "y", "z", "f", "g", "s"], compose_call))

unique_body = ["plam", ["k"],
               ["fst", ["papp",
                        app(["snd", app(app(app(app(app("s", "x"), "y"), "z"), "f"), "g")],
                            ["pair", "h", "w"]),
                        ["dnot", "k"]]]]
add("comp-unique",
    pis([("A", U), ("s", ["is-segal", "A"]), ("x", "A"), ("y", "A"), ("z", "A"),
         ("f", ["shom", "A", "x", "y"]), ("g", ["shom", "A", "y", "z"]),
         ("h", ["shom", "A", "x", "z"]),
         ("w", ["shom2", "A", "x", "y", "z", "f", "g", "h"])],
        ["path", ["k"], ["shom", "A", "x", "z"], "h", compose_call]),
    lams(["A", "s", "x", "y", "z", "f", "g", "h", "w"], unique_body))

add("is-contr-pi",
    pis([("C", ["pi", ["u", Two], U]),
         ("cs", ["pi", ["u", Two], ["is-contr", app("C", "u")]])],
        ["is-contr", ["pi", ["u", Two], app("C", "u")]]),
    lams(["C", "cs"],
         ["pair", ["lam", ["u"], ["fst", app("cs", "u")]],
          ["lam", ["y"], ["plam", ["k"],
                         ["lam", ["u"],
                          ["papp", app(["snd", app("cs", "u")], app("y", "u")), "k"]]]]]))

add("hom-to",
    pis([("A", U), ("F", Bty), ("G", Bty), ("e", ["shom", Bty, "F", "G"]),
         ("u", Two)], ["shom", "A", app("F", "u"), app("G", "u")]),
    lams(["A", "F", "G", "e", "u"], ["text-lam", ["i"], app(tapp("e", "i"), "u")]))

add("hom-from",
    pis([("A", U), ("F", Bty), ("G", Bty),
         ("g", ["pi", ["u", Two], ["shom", "A", app("F", "u"), app("G", "u")]])],
        ["shom", Bty, "F", "G"]),
    lams(["A", "F", "G", "g"],
         ["text-lam", ["i"], ["lam", ["u"], tapp(app("g", "u"), "i")]]))

to_al = ["hom-to", "A", "F", "G", "al"]
to_be = ["hom-to", "A", "G", "H", "be"]
to_p = ["hom-to", "A", "F", "H", "p"]


def hom2_at(u_name, third):
    return ["shom2", "A", app("F", u_name), app("G", u_name), app("H", u_name),
            app(to_al, u_name), app(to_be, u_name), third]


add("hom2-to",
    pis([("A", U), ("F", Bty), ("G", Bty), ("H", Bty),
         ("al", ["shom", Bty, "F", "G"]), ("be", ["shom", Bty, "G", "H"]),
         ("p", ["shom", Bty, "F", "H"]),
         ("c", ["shom2", Bty, "F", "G", "H", "al", "be", "p"]),
         ("u", Two)], hom2_at("u", app(to_p, "u"))),
    lams(["A", "F", "G", "H", "al", "be", "p", "c", "u"],
         ["text-lam", ["i", "j"], app(tapp("c", "i", "j"), "u")]))

add("hom2-from",
    pis([("A", U), ("F", Bty), ("G", Bty), ("H", Bty),
         ("al", ["shom", Bty, "F", "G"]), ("be", ["shom", Bty, "G", "H"]),
         ("p", ["shom", Bty, "F", "H"]),
         ("cells", ["pi", ["u", Two], hom2_at("u", app(to_p, "u"))])],
        ["shom2", Bty, "F", "G", "H", "al", "be", "p"]),
    lams(["A", "F", "G", "H", "al", "be", "p", "cells"],
         ["text-lam", ["i", "j"], ["lam", ["u"], tapp(app("cells", "u"), "i", "j")]]))

pairB = ["sigma", ["p", ["shom", Bty, "F", "H"]],
         ["shom2", Bty, "F", "G", "H", "al", "be", "p"]]
pairA = ["sigma", ["h", ["shom", "A", app("F", "u"), app("H", "u")]], hom2_at("u", "h")]
add("pair-to",
    pis([("A", U), ("F", Bty), ("G", Bty), ("H", Bty),
         ("al", ["shom", Bty, "F", "G"]), ("be", ["shom", Bty, "G", "H"]),
         ("q", pairB), ("u", Two)], pairA),
    lams(["A", "F", "G", "H", "al", "be", "q", "u"],
         ["pair", app(["hom-to", "A", "F", "H", ["fst", "q"]], "u"),
          app(["hom2-to", "A", "F", "G", "H", "al", "be", ["fst", "q"], ["snd", "q"]], "u")]))

fst_of = ["lam", ["u"], ["fst", app("r", "u")]]
add("pair-from",
    pis([("A", U), ("F", Bty), ("G", Bty), ("H", Bty),
         ("al", ["shom", Bty, "F", "G"]), ("be", ["shom", Bty, "G", "H"]),
         ("r", ["pi", ["u", Two], pairA])], pairB),
    lams(["A", "F", "G", "H", "al", "be", "r"],
         ["pair",
          ["hom-from", "A", "F", "H", fst_of],
          ["hom2-from", "A", "F", "G", "H", "al", "be",
           ["hom-from", "A", "F", "H", fst_of],
           ["lam", ["u"], ["snd", app("r", "u")]]]]))

Cty = ["lam", ["u"], pairA]


def fibre(u_name):
    return app(app(app(app(app("s", app("F", u_name)), app("G", u_name)), app("H", u_name)),
               app(to_al, u_name)), app(to_be, u_name))


cs = ["lam", ["u"], fibre("u")]
icp = ["is-contr-pi", Cty, cs]
centre = ["pair-from", "A", "F", "G", "H", "al", "be", ["fst", icp]]
step = ["papp", app(["snd", icp], ["pair-to", "A", "F", "G", "H", "al", "be", "d"]), "k"]
contraction = ["plam", ["k"], ["pair-from", "A", "F", "G", "H", "al", "be", step]]
body = ["pair", centre, ["lam", ["d"], contraction]]
for name in ["be", "al", "H", "G", "F", "s", "A"]:
    body = ["lam", [name], body]
add("is-segal-B",
    pis([("A", U), ("s", ["is-segal", "A"]), ("F", Bty), ("G", Bty), ("H", Bty),
         ("al", ["shom", Bty, "F", "G"]), ("be", ["shom", Bty, "G", "H"])],
        ["sigma", ["c9", pairB],
         ["pi", ["y9", pairB], ["path", ["k9"], pairB, "c9", "y9"]]]),
    body)

exec(io.open("tools/gen_proof.py", encoding="utf-8").read())
