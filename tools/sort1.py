import io


def patch(path, pairs):
    s = io.open(path, encoding="utf-8").read()
    for old, new in pairs:
        assert old in s, (path, old[:70])
        s = s.replace(old, new, 1)
    io.open(path, "w", encoding="utf-8").write(s)


# ---------- arena: SRecOr tag ----------
patch("crates/hyperion-kernel/src/arena.rs", [
    ("""    RecOr = 61,""", """    RecOr = 61,
    /// Tope-disjunction elimination over shape topes.
    SRecOr = 67,"""),
    ("""            66 => Tag::TermsCons,""", """            66 => Tag::TermsCons,
            67 => Tag::SRecOr,"""),
    ("""            | Tag::RecOr
            | Tag::TExt => 4,""", """            | Tag::RecOr
            | Tag::SRecOr
            | Tag::TExt => 4,"""),
    ("""            Tag::RecOr => slot < 4,""", """            Tag::RecOr | Tag::SRecOr => slot < 4,"""),
    ("""    /// Tope-disjunction elimination: `(rec-or phi psi a b)`.""",
     """    /// Shape tope-disjunction elimination: `(srec-or phi psi a b)`.
    pub fn srec_or(&mut self, phi: TermId, psi: TermId, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::SRecOr, phi, psi, a, b))
    }

    /// Tope-disjunction elimination: `(rec-or phi psi a b)`."""),
])

# shift/subst/instantiate: SRecOr behaves like RecOr (all children, no binders)
for fn_marker in ["fn instantiate_top", "pub(crate) fn shift(", "pub(crate) fn subst_at("]:
    pass
p = "crates/hyperion-kernel/src/arena.rs"
s = io.open(p, encoding="utf-8").read()
s = s.replace("""            Tag::RecOr => {
                self.map_ext(node, |arena, child| arena.shift(child, cutoff, by, depth))?
            }""",
"""            Tag::RecOr | Tag::SRecOr => {
                self.map_ext(node, |arena, child| arena.shift(child, cutoff, by, depth))?
            }""")
s = s.replace("""            Tag::RecOr => {
                self.map_ext(node, |arena, child| {
                    arena.subst_at(child, index, replacement, depth)
                })?
            }""",
"""            Tag::RecOr | Tag::SRecOr => {
                self.map_ext(node, |arena, child| {
                    arena.subst_at(child, index, replacement, depth)
                })?
            }""")
s = s.replace("""            Tag::RecOr => {
                self.map_ext(node, |arena, child| {
                    arena.instantiate_top(child, replacement, depth)
                })?
            }""",
"""            Tag::RecOr | Tag::SRecOr => {
                self.map_ext(node, |arena, child| {
                    arena.instantiate_top(child, replacement, depth)
                })?
            }""")
io.open(p, "w", encoding="utf-8").write(s)

# ---------- value: Sort on RecOr ----------
patch("crates/hyperion-kernel/src/value.rs", [
    ("""    /// Tope-disjunction elimination, stuck until a branch is decided. The
    /// two topes are in canonical form over absolute dimension levels.
    RecOr {
        phi: crate::ext::Tope,
        psi: crate::ext::Tope,
        left: Rc<Val>,
        right: Rc<Val>,
    },""",
     """    /// Tope-disjunction elimination, stuck until a branch is decided. The
    /// two topes are in canonical form over absolute levels of the sort named
    /// by `sort`.
    RecOr {
        sort: Sort,
        phi: crate::ext::Tope,
        psi: crate::ext::Tope,
        left: Rc<Val>,
        right: Rc<Val>,
    },"""),
    ("""pub(crate) enum Spine {""",
     """/// Which family of topes a stuck disjunction elimination belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sort {
    /// Directed dimensions (`Ext`, `comp`).
    Dim,
    /// Variables of the interval type (`TExt`).
    Shape,
}

pub(crate) enum Spine {"""),
    ("""            Tag::RecOr => crate::recor::eval_rec_or(self, node, env, depth + 1),""",
     """            Tag::RecOr => crate::recor::eval_rec_or(self, node, env, depth + 1, Sort::Dim),
            Tag::SRecOr => crate::recor::eval_rec_or(self, node, env, depth + 1, Sort::Shape),"""),
])
print("arena/value sort ok")
