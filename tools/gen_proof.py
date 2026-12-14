# The associativity proof's entries. Executed by tools/gen_assoc.py, which
# provides add, pis, lams, app, tapp, le, tor, tand, wall, U, Two, Bty, entries.

params = [("A", U), ("s", ["is-segal", "A"]), ("w", "A"), ("x", "A"), ("y", "A"), ("z", "A"),
          ("f", ["shom", "A", "w", "x"]), ("g", ["shom", "A", "x", "y"]),
          ("h", ["shom", "A", "y", "z"])]
param_names = [name for name, _ in params]

c1 = ["compose", "A", "w", "x", "y", "f", "g", "s"]
c2 = ["compose", "A", "x", "y", "z", "g", "h", "s"]
Lc = ["compose", "A", "w", "y", "z", c1, "h", "s"]
Rc = ["compose", "A", "w", "x", "z", "f", c2, "s"]
T1 = ["iscomp", "A", "s", "w", "x", "y", "f", "g"]
T2 = ["iscomp", "A", "s", "x", "y", "z", "g", "h"]
Ftr = ["lam", ["u"], tapp("f", "u")]
Gtr = ["lam", ["u"], tapp("g", "u")]
Htr = ["lam", ["u"], tapp("h", "u")]

add("iscomp",
    pis([("A", U), ("s", ["is-segal", "A"]), ("x", "A"), ("y", "A"), ("z", "A"),
         ("f", ["shom", "A", "x", "y"]), ("g", ["shom", "A", "y", "z"])],
        ["shom2", "A", "x", "y", "z", "f", "g",
         ["compose", "A", "x", "y", "z", "f", "g", "s"]]),
    lams(["A", "s", "x", "y", "z", "f", "g"],
         ["snd", ["fst", app(app(app(app(app("s", "x"), "y"), "z"), "f"), "g")]]))


def square(name, cell, left_edge, right_edge):
    body = ["text-lam", ["i"], ["lam", ["t"],
            ["srec-or", le("t", "i"), le("i", "t"),
             tapp(cell, "i", "t"), tapp(cell, "t", "i")]]]
    add(name, pis(params, ["shom", Bty, left_edge, right_edge]),
        lams(param_names, body))


square("square-fg", T1, Ftr, Gtr)
square("square-gh", T2, Gtr, Htr)

sq_fg = ["square-fg"] + param_names
sq_gh = ["square-gh"] + param_names
segalB = ["is-segal-B", "A", "s", Ftr, Gtr, Htr, sq_fg, sq_gh]
bpair = ["fst", segalB]
pair_ty = ["sigma", ["p", ["shom", Bty, Ftr, Htr]],
           ["shom2", Bty, Ftr, Gtr, Htr, sq_fg, sq_gh, "p"]]
add("segal-B-pair", pis(params, pair_ty), lams(param_names, bpair))

pair_of = ["segal-B-pair"] + param_names
pp = ["fst", pair_of]
QQ = ["snd", pair_of]

ell_of = ["ell"] + param_names
add("ell", pis(params, ["shom", "A", "w", "z"]),
    lams(param_names, ["text-lam", ["t"], app(tapp(pp, "t"), "t")]))

add("phi1", pis(params, ["shom2", "A", "w", "y", "z", c1, "h", ell_of]),
    lams(param_names, ["text-lam", ["u", "k"], app(tapp(QQ, "u", "k"), "u")]))

add("phi2", pis(params, ["shom2", "A", "w", "x", "z", "f", c2, ell_of]),
    lams(param_names, ["text-lam", ["u", "k"], app(tapp(QQ, "u", "k"), "k")]))

add("sym",
    pis([("T", U), ("x", "T"), ("y", "T"), ("p", ["path", ["k"], "T", "x", "y"])],
        ["path", ["k"], "T", "y", "x"]),
    lams(["T", "x", "y", "p"], ["plam", ["k"], ["papp", "p", ["dnot", "k"]]]))

concat_body = ["plam", ["k"],
               ["comp", ["i"], "T", ["papp", "p", "d0"],
                wall(["eq", "k", 0], ["papp", "p", ["dand", "i", "k"]],
                     wall(["eq", "k", 1], ["papp", "q", ["dand", "i", "k"]], []))]]
add("concat",
    pis([("T", U), ("x", "T"), ("y", "T"), ("z", "T"),
         ("p", ["path", ["k"], "T", "x", "y"]), ("q", ["path", ["k"], "T", "y", "z"])],
        ["path", ["k"], "T", "x", "z"]),
    lams(["T", "x", "y", "z", "p", "q"], concat_body))

p1 = ["comp-unique", "A", "s", "w", "y", "z", c1, "h", ell_of, ["phi1"] + param_names]
p2 = ["comp-unique", "A", "s", "w", "x", "z", "f", c2, ell_of, ["phi2"] + param_names]
final = ["concat", ["shom", "A", "w", "z"], Lc, ell_of, Rc,
         ["sym", ["shom", "A", "w", "z"], ell_of, Lc, p1], p2]
add("segal-associativity",
    pis(params, ["path", ["k"], ["shom", "A", "w", "z"], Lc, Rc]),
    lams(param_names, final))

io.open("target/probe/assoc.ht", "w", encoding="utf-8").write(
    chr(10).join(S(e) for e in entries) + chr(10))
print("entries:", len(entries))
