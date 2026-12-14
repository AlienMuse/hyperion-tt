//! Indexed term arena with structural interning.
//!
//! Every node is immutable and canonicalised by structure: two structurally
//! equal nodes receive the same handle. Handle equality is therefore a sound
//! fast path for definitional equality of canonical forms.

use std::collections::HashMap;

use crate::core::{Failure, Kind};

/// A term handle. Handles are only meaningful inside one arena.
pub type TermId = u32;

/// Core node tags. The numeric values are the package format tags.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tag {
    Univ = 0,
    Bool = 1,
    True = 2,
    False = 3,
    Var = 4,
    Global = 5,
    Pi = 6,
    Lam = 7,
    App = 8,
    Sigma = 9,
    Pair = 10,
    Fst = 11,
    Snd = 12,
    Nat = 13,
    Zero = 14,
    Suc = 15,
    BoolElim = 16,
    NatElim = 17,
    Ann = 18,
    D0 = 19,
    D1 = 20,
    DVar = 21,
    DAnd = 22,
    DOr = 23,
    DNot = 24,
    PathP = 25,
    PathLam = 26,
    PathApp = 27,
    FaceTop = 28,
    FaceBot = 29,
    FaceEq = 30,
    FaceAnd = 31,
    FaceOr = 32,
    FaceNot = 33,
    Comp = 34,
    WallsEmpty = 35,
    Wall = 36,
    Glue = 37,
    GlueElem = 38,
    Unglue = 39,
    Two = 40,
    Two0 = 41,
    Two1 = 42,
    TwoElim = 43,
    Le = 44,
    Empty = 45,
    EmptyElim = 46,
    Hom = 47,
    HomLam = 48,
    HomApp = 49,
    Vertex = 50,
    Ext = 51,
    ExtLam = 52,
    ExtApp = 53,
    DimsNil = 54,
    DimsCons = 55,
    TopeLe = 56,
    TopeTop = 57,
    TopeBot = 58,
    TopeAnd = 59,
    TopeOr = 60,
    RecOr = 61,
    /// Tope-disjunction elimination over shape topes.
    SRecOr = 67,
    /// Extension type over the interval type `Two` (binds ordinary variables).
    TExt = 62,
    TExtLam = 63,
    TExtApp = 64,
    TermsNil = 65,
    TermsCons = 66,
    /// Face-disjunction elimination: a system split on a cubical face.
    ///
    /// `fsplit φ a b` is `a` where `φ` holds and `b` elsewhere. It is the
    /// syntax for the partial elements of CCHM systems, which `Glue` needs
    /// when a universe composition carries more than one wall (GL.3).
    FSplit = 68,
    /// A higher inductive type: universe level and constructor list (HIT.1).
    Data = 69,
    /// A HIT constructor: argument telescope, dimension count, boundary walls.
    Ctor = 70,
    /// Constructor application: HIT, constructor, parameters and arguments, dims.
    Con = 71,
    /// HIT elimination: motive (binds the scrutinee), cases, scrutinee.
    HitElim = 72,
    /// Transport with a face, `trans^i A ψ a` (CHM 2018 §3.2); binds `i`.
    HTrans = 73,
    /// Internal, never in a package: parameter `k` of a HIT family at a dim.
    HParam = 74,
}

impl Tag {
    /// Decode a package tag byte.
    pub fn from_u8(byte: u8) -> Option<Self> {
        Some(match byte {
            0 => Tag::Univ,
            1 => Tag::Bool,
            2 => Tag::True,
            3 => Tag::False,
            4 => Tag::Var,
            5 => Tag::Global,
            6 => Tag::Pi,
            7 => Tag::Lam,
            8 => Tag::App,
            9 => Tag::Sigma,
            10 => Tag::Pair,
            11 => Tag::Fst,
            12 => Tag::Snd,
            13 => Tag::Nat,
            14 => Tag::Zero,
            15 => Tag::Suc,
            16 => Tag::BoolElim,
            17 => Tag::NatElim,
            18 => Tag::Ann,
            19 => Tag::D0,
            20 => Tag::D1,
            21 => Tag::DVar,
            22 => Tag::DAnd,
            23 => Tag::DOr,
            24 => Tag::DNot,
            25 => Tag::PathP,
            26 => Tag::PathLam,
            27 => Tag::PathApp,
            28 => Tag::FaceTop,
            29 => Tag::FaceBot,
            30 => Tag::FaceEq,
            31 => Tag::FaceAnd,
            32 => Tag::FaceOr,
            33 => Tag::FaceNot,
            34 => Tag::Comp,
            35 => Tag::WallsEmpty,
            36 => Tag::Wall,
            37 => Tag::Glue,
            38 => Tag::GlueElem,
            39 => Tag::Unglue,
            40 => Tag::Two,
            41 => Tag::Two0,
            42 => Tag::Two1,
            43 => Tag::TwoElim,
            44 => Tag::Le,
            45 => Tag::Empty,
            46 => Tag::EmptyElim,
            47 => Tag::Hom,
            48 => Tag::HomLam,
            49 => Tag::HomApp,
            50 => Tag::Vertex,
            51 => Tag::Ext,
            52 => Tag::ExtLam,
            53 => Tag::ExtApp,
            54 => Tag::DimsNil,
            55 => Tag::DimsCons,
            56 => Tag::TopeLe,
            57 => Tag::TopeTop,
            58 => Tag::TopeBot,
            59 => Tag::TopeAnd,
            60 => Tag::TopeOr,
            61 => Tag::RecOr,
            62 => Tag::TExt,
            63 => Tag::TExtLam,
            64 => Tag::TExtApp,
            65 => Tag::TermsNil,
            66 => Tag::TermsCons,
            67 => Tag::SRecOr,
            68 => Tag::FSplit,
            69 => Tag::Data,
            70 => Tag::Ctor,
            71 => Tag::Con,
            72 => Tag::HitElim,
            73 => Tag::HTrans,
            74 => Tag::HParam,
            _ => return None,
        })
    }

    /// Number of u32 fields carried by this tag.
    pub fn arity(self) -> usize {
        match self {
            Tag::Bool
            | Tag::True
            | Tag::False
            | Tag::Nat
            | Tag::Zero
            | Tag::D0
            | Tag::D1
            | Tag::FaceTop
            | Tag::FaceBot
            | Tag::WallsEmpty
            | Tag::Two
            | Tag::Two0
            | Tag::Two1
            | Tag::Empty
            | Tag::DimsNil
            | Tag::TopeTop
            | Tag::TopeBot
            | Tag::TermsNil => 0,
            Tag::Univ
            | Tag::Var
            | Tag::Global
            | Tag::Lam
            | Tag::Fst
            | Tag::Snd
            | Tag::Suc
            | Tag::DVar
            | Tag::DNot
            | Tag::PathLam
            | Tag::FaceNot
            | Tag::Unglue
            | Tag::HomLam
            | Tag::Vertex => 1,
            Tag::Pi
            | Tag::App
            | Tag::Sigma
            | Tag::Pair
            | Tag::Ann
            | Tag::DAnd
            | Tag::DOr
            | Tag::PathApp
            | Tag::FaceEq
            | Tag::FaceAnd
            | Tag::FaceOr
            | Tag::Le
            | Tag::EmptyElim
            | Tag::HomApp
            | Tag::ExtLam
            | Tag::ExtApp
            | Tag::DimsCons
            | Tag::TopeLe
            | Tag::TopeAnd
            | Tag::TopeOr
            | Tag::TExtLam
            | Tag::TExtApp
            | Tag::TermsCons => 2,
            Tag::PathP | Tag::Comp | Tag::Wall | Tag::GlueElem | Tag::Hom => 3,
            Tag::FSplit | Tag::Ctor | Tag::HitElim | Tag::HTrans | Tag::HParam => 3,
            Tag::Data => 2,
            Tag::Con => 4,
            Tag::BoolElim
            | Tag::NatElim
            | Tag::Glue
            | Tag::TwoElim
            | Tag::Ext
            | Tag::RecOr
            | Tag::SRecOr
            | Tag::TExt => 4,
        }
    }

    /// Whether field `slot` is a term reference rather than literal data.
    pub fn is_child(self, slot: usize) -> bool {
        match self {
            Tag::Pi | Tag::Sigma | Tag::App | Tag::Pair | Tag::Ann => slot < 2,
            Tag::Lam | Tag::Fst | Tag::Snd | Tag::Suc => slot < 1,
            Tag::BoolElim | Tag::NatElim | Tag::TwoElim => slot < 4,
            Tag::DAnd
            | Tag::DOr
            | Tag::PathApp
            | Tag::FaceAnd
            | Tag::FaceOr
            | Tag::Le
            | Tag::EmptyElim
            | Tag::HomApp
            | Tag::ExtApp
            | Tag::DimsCons
            | Tag::TopeLe
            | Tag::TopeAnd
            | Tag::TopeOr => slot < 2,
            Tag::DNot | Tag::PathLam | Tag::FaceNot | Tag::Unglue | Tag::HomLam | Tag::Vertex => {
                slot < 1
            }
            Tag::PathP | Tag::Comp | Tag::Wall | Tag::GlueElem | Tag::Hom => slot < 3,
            Tag::FSplit | Tag::HitElim | Tag::HTrans => slot < 3,
            Tag::Data => slot == 1,
            Tag::Ctor => slot == 0 || slot == 2,
            Tag::Con => slot >= 2,
            Tag::HParam => slot < 2,
            Tag::Glue => slot < 4,
            // The arity of an extension type and of an extension abstraction is
            // literal data; the family, the tope and the walls are children.
            Tag::Ext => (1..4).contains(&slot),
            Tag::ExtLam => slot == 1,
            Tag::RecOr | Tag::SRecOr => slot < 4,
            Tag::TExt => (1..4).contains(&slot),
            Tag::TExtLam => slot == 1,
            Tag::TExtApp | Tag::TermsCons => slot < 2,
            Tag::Univ
            | Tag::Bool
            | Tag::True
            | Tag::False
            | Tag::Var
            | Tag::Global
            | Tag::Nat
            | Tag::Zero
            | Tag::D0
            | Tag::D1
            | Tag::DVar
            | Tag::FaceTop
            | Tag::FaceBot
            | Tag::WallsEmpty
            | Tag::FaceEq
            | Tag::Two
            | Tag::Two0
            | Tag::Two1
            | Tag::Empty
            | Tag::DimsNil
            | Tag::TermsNil
            | Tag::TopeTop
            | Tag::TopeBot => false,
        }
    }
}

/// A canonical term node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Node {
    pub tag: Tag,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl Node {
    pub(crate) fn new(tag: Tag, a: u32, b: u32, c: u32, d: u32) -> Self {
        Self { tag, a, b, c, d }
    }
}

/// Term arena with a structural interning table.
#[derive(Default, Clone)]
pub struct Arena {
    nodes: Vec<Node>,
    table: HashMap<Node, TermId>,
}

impl Arena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Fetch a node. Only valid handles from this arena are accepted.
    pub fn node(&self, id: TermId) -> Node {
        self.nodes
            .get(id as usize)
            .copied()
            .expect("IN.1: dangling term handle")
    }

    /// Intern a node, returning its canonical handle.
    pub fn intern(&mut self, node: Node) -> TermId {
        if let Some(&id) = self.table.get(&node) {
            return id;
        }
        let id = self.nodes.len() as TermId;
        self.nodes.push(node);
        self.table.insert(node, id);
        id
    }

    pub fn univ(&mut self, level: u32) -> TermId {
        self.intern(Node::new(Tag::Univ, level, 0, 0, 0))
    }

    pub fn bool_ty(&mut self) -> TermId {
        self.intern(Node::new(Tag::Bool, 0, 0, 0, 0))
    }

    pub fn true_(&mut self) -> TermId {
        self.intern(Node::new(Tag::True, 0, 0, 0, 0))
    }

    pub fn false_(&mut self) -> TermId {
        self.intern(Node::new(Tag::False, 0, 0, 0, 0))
    }

    pub fn var(&mut self, index: u32) -> TermId {
        self.intern(Node::new(Tag::Var, index, 0, 0, 0))
    }

    pub fn global(&mut self, index: u32) -> TermId {
        self.intern(Node::new(Tag::Global, index, 0, 0, 0))
    }

    pub fn pi(&mut self, domain: TermId, codomain: TermId) -> TermId {
        self.intern(Node::new(Tag::Pi, domain, codomain, 0, 0))
    }

    pub fn lam(&mut self, body: TermId) -> TermId {
        self.intern(Node::new(Tag::Lam, body, 0, 0, 0))
    }

    pub fn app(&mut self, function: TermId, argument: TermId) -> TermId {
        self.intern(Node::new(Tag::App, function, argument, 0, 0))
    }

    pub fn sigma(&mut self, first: TermId, second: TermId) -> TermId {
        self.intern(Node::new(Tag::Sigma, first, second, 0, 0))
    }

    pub fn pair(&mut self, first: TermId, second: TermId) -> TermId {
        self.intern(Node::new(Tag::Pair, first, second, 0, 0))
    }

    pub fn fst(&mut self, pair: TermId) -> TermId {
        self.intern(Node::new(Tag::Fst, pair, 0, 0, 0))
    }

    pub fn snd(&mut self, pair: TermId) -> TermId {
        self.intern(Node::new(Tag::Snd, pair, 0, 0, 0))
    }

    pub fn nat(&mut self) -> TermId {
        self.intern(Node::new(Tag::Nat, 0, 0, 0, 0))
    }

    pub fn zero(&mut self) -> TermId {
        self.intern(Node::new(Tag::Zero, 0, 0, 0, 0))
    }

    pub fn suc(&mut self, predecessor: TermId) -> TermId {
        self.intern(Node::new(Tag::Suc, predecessor, 0, 0, 0))
    }

    pub fn bool_elim(&mut self, motive: TermId, yes: TermId, no: TermId, at: TermId) -> TermId {
        self.intern(Node::new(Tag::BoolElim, motive, yes, no, at))
    }

    pub fn nat_elim(&mut self, motive: TermId, zero: TermId, step: TermId, at: TermId) -> TermId {
        self.intern(Node::new(Tag::NatElim, motive, zero, step, at))
    }

    pub fn ann(&mut self, term: TermId, ty: TermId) -> TermId {
        self.intern(Node::new(Tag::Ann, term, ty, 0, 0))
    }

    pub fn d0(&mut self) -> TermId {
        self.intern(Node::new(Tag::D0, 0, 0, 0, 0))
    }

    pub fn d1(&mut self) -> TermId {
        self.intern(Node::new(Tag::D1, 0, 0, 0, 0))
    }

    pub fn dvar(&mut self, index: u32) -> TermId {
        self.intern(Node::new(Tag::DVar, index, 0, 0, 0))
    }

    pub fn dand(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::DAnd, a, b, 0, 0))
    }

    pub fn dor(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::DOr, a, b, 0, 0))
    }

    pub fn dnot(&mut self, a: TermId) -> TermId {
        self.intern(Node::new(Tag::DNot, a, 0, 0, 0))
    }

    pub fn path(&mut self, family: TermId, left: TermId, right: TermId) -> TermId {
        self.intern(Node::new(Tag::PathP, family, left, right, 0))
    }

    pub fn path_lam(&mut self, body: TermId) -> TermId {
        self.intern(Node::new(Tag::PathLam, body, 0, 0, 0))
    }

    pub fn path_app(&mut self, path: TermId, dim: TermId) -> TermId {
        self.intern(Node::new(Tag::PathApp, path, dim, 0, 0))
    }

    pub fn face_top(&mut self) -> TermId {
        self.intern(Node::new(Tag::FaceTop, 0, 0, 0, 0))
    }

    pub fn face_bot(&mut self) -> TermId {
        self.intern(Node::new(Tag::FaceBot, 0, 0, 0, 0))
    }

    pub fn face_eq(&mut self, index: u32, end: u32) -> TermId {
        self.intern(Node::new(Tag::FaceEq, index, end, 0, 0))
    }

    pub fn face_and(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::FaceAnd, a, b, 0, 0))
    }

    pub fn face_or(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::FaceOr, a, b, 0, 0))
    }

    pub fn face_not(&mut self, a: TermId) -> TermId {
        self.intern(Node::new(Tag::FaceNot, a, 0, 0, 0))
    }

    /// Face-disjunction elimination: `(fsplit a b φ)` (GL.3).
    ///
    /// The branches are the children (slots 0 and 1) and the face is the
    /// literal third field, so the node keeps the strictly decreasing child
    /// order the format requires (FMT.5): a face is built before the branches
    /// that mention it, and the branches before any value that splits on it.
    pub fn fsplit(&mut self, left: TermId, right: TermId, face: TermId) -> TermId {
        self.intern(Node::new(Tag::FSplit, left, right, face, 0))
    }

    pub fn comp(&mut self, family: TermId, base: TermId, walls: TermId) -> TermId {
        self.intern(Node::new(Tag::Comp, family, base, walls, 0))
    }

    pub fn walls_empty(&mut self) -> TermId {
        self.intern(Node::new(Tag::WallsEmpty, 0, 0, 0, 0))
    }

    pub fn wall(&mut self, face: TermId, term: TermId, rest: TermId) -> TermId {
        self.intern(Node::new(Tag::Wall, face, term, rest, 0))
    }

    pub fn glue_type(&mut self, face: TermId, ty: TermId, base: TermId, equiv: TermId) -> TermId {
        self.intern(Node::new(Tag::Glue, face, ty, base, equiv))
    }

    pub fn glue_elem(&mut self, face: TermId, term: TermId, base: TermId) -> TermId {
        self.intern(Node::new(Tag::GlueElem, face, term, base, 0))
    }

    pub fn unglue(&mut self, value: TermId) -> TermId {
        self.intern(Node::new(Tag::Unglue, value, 0, 0, 0))
    }

    pub fn two(&mut self) -> TermId {
        self.intern(Node::new(Tag::Two, 0, 0, 0, 0))
    }

    pub fn two0(&mut self) -> TermId {
        self.intern(Node::new(Tag::Two0, 0, 0, 0, 0))
    }

    pub fn two1(&mut self) -> TermId {
        self.intern(Node::new(Tag::Two1, 0, 0, 0, 0))
    }

    pub fn two_elim(&mut self, motive: TermId, case0: TermId, case1: TermId, at: TermId) -> TermId {
        self.intern(Node::new(Tag::TwoElim, motive, case0, case1, at))
    }

    pub fn le(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::Le, a, b, 0, 0))
    }

    pub fn empty(&mut self) -> TermId {
        self.intern(Node::new(Tag::Empty, 0, 0, 0, 0))
    }

    pub fn empty_elim(&mut self, ty: TermId, proof: TermId) -> TermId {
        self.intern(Node::new(Tag::EmptyElim, ty, proof, 0, 0))
    }

    pub fn hom(&mut self, ty: TermId, left: TermId, right: TermId) -> TermId {
        self.intern(Node::new(Tag::Hom, ty, left, right, 0))
    }

    pub fn hom_lam(&mut self, body: TermId) -> TermId {
        self.intern(Node::new(Tag::HomLam, body, 0, 0, 0))
    }

    pub fn hom_app(&mut self, hom: TermId, dim: TermId) -> TermId {
        self.intern(Node::new(Tag::HomApp, hom, dim, 0, 0))
    }

    pub fn vertex(&mut self, dim: TermId) -> TermId {
        self.intern(Node::new(Tag::Vertex, dim, 0, 0, 0))
    }

    /// An extension type `Ext(Δ, φ, A, walls)` over `arity` directed dimensions.
    pub fn ext(&mut self, arity: u32, phi: TermId, family: TermId, walls: TermId) -> TermId {
        self.intern(Node::new(Tag::Ext, arity, phi, family, walls))
    }

    /// An extension abstraction binding `arity` directed dimensions.
    pub fn ext_lam(&mut self, arity: u32, body: TermId) -> TermId {
        self.intern(Node::new(Tag::ExtLam, arity, body, 0, 0))
    }

    /// An extension application to a list of dimensions.
    pub fn ext_app(&mut self, ext: TermId, dims: TermId) -> TermId {
        self.intern(Node::new(Tag::ExtApp, ext, dims, 0, 0))
    }

    pub fn dims_nil(&mut self) -> TermId {
        self.intern(Node::new(Tag::DimsNil, 0, 0, 0, 0))
    }

    pub fn dims_cons(&mut self, dim: TermId, rest: TermId) -> TermId {
        self.intern(Node::new(Tag::DimsCons, dim, rest, 0, 0))
    }

    pub fn tope_le(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::TopeLe, a, b, 0, 0))
    }

    /// An extension type over the interval type: `text(arity, phi, family, walls)`.
    pub fn text(&mut self, arity: u32, phi: TermId, family: TermId, walls: TermId) -> TermId {
        self.intern(Node::new(Tag::TExt, arity, phi, family, walls))
    }

    /// An abstraction over `arity` ordinary variables of type `Two`.
    pub fn text_lam(&mut self, arity: u32, body: TermId) -> TermId {
        self.intern(Node::new(Tag::TExtLam, arity, body, 0, 0))
    }

    /// Application of an extension element to a list of elements of `Two`.
    pub fn text_app(&mut self, function: TermId, args: TermId) -> TermId {
        self.intern(Node::new(Tag::TExtApp, function, args, 0, 0))
    }

    /// A list of `Two` terms, innermost first.
    pub fn terms_nil(&mut self) -> TermId {
        self.intern(Node::new(Tag::TermsNil, 0, 0, 0, 0))
    }

    pub fn terms_cons(&mut self, head: TermId, tail: TermId) -> TermId {
        self.intern(Node::new(Tag::TermsCons, head, tail, 0, 0))
    }

    /// Shape tope-disjunction elimination: `(srec-or phi psi a b)`.
    pub fn srec_or(&mut self, phi: TermId, psi: TermId, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::SRecOr, phi, psi, a, b))
    }

    /// Tope-disjunction elimination: `(rec-or phi psi a b)`.
    pub fn rec_or(&mut self, phi: TermId, psi: TermId, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::RecOr, phi, psi, a, b))
    }

    pub fn tope_top(&mut self) -> TermId {
        self.intern(Node::new(Tag::TopeTop, 0, 0, 0, 0))
    }

    pub fn tope_bot(&mut self) -> TermId {
        self.intern(Node::new(Tag::TopeBot, 0, 0, 0, 0))
    }

    pub fn tope_and(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::TopeAnd, a, b, 0, 0))
    }

    pub fn tope_or(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::new(Tag::TopeOr, a, b, 0, 0))
    }

    /// Shift free dimension variables at or above `cutoff` by `by`.
    ///
    /// Ordinary variables are untouched. This is needed when a term is placed
    /// under a new dimension binder, for example the family of a generated
    /// `PathP`.
    pub(crate) fn shift_dim(
        &mut self,
        id: TermId,
        cutoff: u32,
        by: u32,
        depth: u32,
    ) -> Result<TermId, Failure> {
        if by == 0 {
            return Ok(id);
        }
        crate::core::check_depth(depth)?;
        let node = self.node(id);
        let tag = node.tag;
        let mut fields = [node.a, node.b, node.c, node.d];
        if matches!(tag, Tag::DVar | Tag::FaceEq) && fields[0] >= cutoff {
            fields[0] += by;
        }
        let arity = tag.arity();
        let shape_arity = fields[0];
        for (slot, field) in fields.iter_mut().enumerate().take(arity) {
            if !tag.is_child(slot) {
                continue;
            }
            let inner_cutoff = match tag {
                Tag::Comp if slot != 1 => cutoff + 1,
                Tag::PathP | Tag::PathLam | Tag::HomLam | Tag::HTrans | Tag::HParam
                    if slot == 0 =>
                {
                    cutoff + 1
                }
                // Extension types and abstractions bind `arity` directed dims.
                Tag::Ext | Tag::ExtLam => cutoff + shape_arity,
                _ => cutoff,
            };
            *field = self.shift_dim(*field, inner_cutoff, by, depth + 1)?;
        }
        Ok(self.intern(Node::new(tag, fields[0], fields[1], fields[2], fields[3])))
    }

    /// Swap dimension levels `cutoff` and `cutoff + 1` everywhere.
    ///
    /// Used when a path family is re-nested under a new composition binder:
    /// the original binder order `(composition, path)` becomes
    /// `(path, composition)`.
    pub(crate) fn swap_dim01(
        &mut self,
        id: TermId,
        cutoff: u32,
        depth: u32,
    ) -> Result<TermId, Failure> {
        crate::core::check_depth(depth)?;
        let node = self.node(id);
        let tag = node.tag;
        let mut fields = [node.a, node.b, node.c, node.d];
        if matches!(tag, Tag::DVar | Tag::FaceEq) {
            if fields[0] == cutoff {
                fields[0] = cutoff + 1;
            } else if fields[0] == cutoff + 1 {
                fields[0] = cutoff;
            }
        }
        let arity = tag.arity();
        let shape_arity = fields[0];
        for (slot, field) in fields.iter_mut().enumerate().take(arity) {
            if !tag.is_child(slot) {
                continue;
            }
            let inner_cutoff = match tag {
                Tag::Comp if slot == 0 || slot == 2 => cutoff + 1,
                Tag::PathP | Tag::PathLam | Tag::HomLam | Tag::HTrans | Tag::HParam
                    if slot == 0 =>
                {
                    cutoff + 1
                }
                Tag::Ext | Tag::ExtLam => cutoff + shape_arity,
                _ => cutoff,
            };
            *field = self.swap_dim01(*field, inner_cutoff, depth + 1)?;
        }
        Ok(self.intern(Node::new(tag, fields[0], fields[1], fields[2], fields[3])))
    }

    /// Substitute a dimension term for a free dimension variable.
    ///
    /// Dimension binders stay in place. A face atom whose variable is
    /// replaced by a compound term is rebuilt as a face formula.
    pub(crate) fn subst_dim(
        &mut self,
        id: TermId,
        index: u32,
        replacement: TermId,
        depth: u32,
    ) -> Result<TermId, Failure> {
        crate::core::check_depth(depth)?;
        let node = self.node(id);
        let tag = node.tag;
        if tag == Tag::DVar && node.a == index + depth {
            return self.shift_dim(replacement, 0, depth, depth + 1);
        }
        if tag == Tag::FaceEq {
            if node.a == index + depth {
                let end = node.b != 0;
                let replacement = self.shift_dim(replacement, 0, depth, depth + 1)?;
                return self.face_eq_term(replacement, end, depth + 1);
            }
            return Ok(id);
        }
        let mut fields = [node.a, node.b, node.c, node.d];
        let arity = tag.arity();
        let shape_arity = fields[0];
        for (slot, field) in fields.iter_mut().enumerate().take(arity) {
            if !tag.is_child(slot) {
                continue;
            }
            let inner_cutoff = match tag {
                Tag::Comp if slot == 0 || slot == 2 => depth + 1,
                Tag::PathP | Tag::PathLam | Tag::HomLam | Tag::HTrans | Tag::HParam
                    if slot == 0 =>
                {
                    depth + 1
                }
                Tag::Ext | Tag::ExtLam => depth + shape_arity,
                _ => depth,
            };
            *field = self.subst_dim(*field, index, replacement, inner_cutoff)?;
        }
        Ok(self.intern(Node::new(tag, fields[0], fields[1], fields[2], fields[3])))
    }

    /// The face formula `dim = end`, for an arbitrary dimension term.
    pub(crate) fn face_eq_term(
        &mut self,
        dim: TermId,
        end: bool,
        depth: u32,
    ) -> Result<TermId, Failure> {
        crate::core::check_depth(depth)?;
        let node = self.node(dim);
        Ok(match node.tag {
            Tag::D0 => {
                if end {
                    self.face_bot()
                } else {
                    self.face_top()
                }
            }
            Tag::D1 => {
                if end {
                    self.face_top()
                } else {
                    self.face_bot()
                }
            }
            Tag::DNot => {
                let inner = node.a;
                return self.face_eq_term(inner, !end, depth + 1);
            }
            Tag::DAnd => {
                let a = node.a;
                let b = node.b;
                if end {
                    let left = self.face_eq_term(a, true, depth + 1)?;
                    let right = self.face_eq_term(b, true, depth + 1)?;
                    self.face_and(left, right)
                } else {
                    let left = self.face_eq_term(a, false, depth + 1)?;
                    let right = self.face_eq_term(b, false, depth + 1)?;
                    self.face_or(left, right)
                }
            }
            Tag::DOr => {
                let a = node.a;
                let b = node.b;
                if end {
                    let left = self.face_eq_term(a, true, depth + 1)?;
                    let right = self.face_eq_term(b, true, depth + 1)?;
                    self.face_or(left, right)
                } else {
                    let left = self.face_eq_term(a, false, depth + 1)?;
                    let right = self.face_eq_term(b, false, depth + 1)?;
                    self.face_and(left, right)
                }
            }
            Tag::DVar => self.face_eq(node.a, u32::from(end)),
            _ => {
                return Err(internal("IN.5: face atom over a non-dimension term"));
            }
        })
    }

    /// Instantiate the outermost ordinary binder: replace variable `0` by
    /// `replacement` and lower every free variable by one.
    ///
    /// This is the beta step that removes a binder, unlike `subst_at`, which
    /// keeps the binder structure intact.
    pub(crate) fn instantiate_top(
        &mut self,
        id: TermId,
        replacement: TermId,
        depth: u32,
    ) -> Result<TermId, Failure> {
        crate::core::check_depth(depth)?;
        let node = self.node(id);
        if matches!(node.tag, Tag::Ext | Tag::ExtLam | Tag::ExtApp) {
            return self.map_ext(node, |arena, child| {
                arena.instantiate_top(child, replacement, depth)
            });
        }
        let rebuilt = match node.tag {
            Tag::TExt => {
                let inner = depth + node.a;
                let phi = self.instantiate_top(node.b, replacement, inner)?;
                let family = self.instantiate_top(node.c, replacement, inner)?;
                let walls = self.instantiate_top(node.d, replacement, inner)?;
                self.text(node.a, phi, family, walls)
            }
            Tag::TExtLam => {
                let inner = depth + node.a;
                let body = self.instantiate_top(node.b, replacement, inner)?;
                self.text_lam(node.a, body)
            }
            Tag::TExtApp => {
                let function = self.instantiate_top(node.a, replacement, depth)?;
                let args = self.instantiate_top(node.b, replacement, depth)?;
                self.text_app(function, args)
            }
            Tag::TermsCons => {
                let head = self.instantiate_top(node.a, replacement, depth)?;
                let tail = self.instantiate_top(node.b, replacement, depth)?;
                self.terms_cons(head, tail)
            }

            Tag::RecOr | Tag::SRecOr | Tag::FSplit => self.map_ext(node, |arena, child| {
                arena.instantiate_top(child, replacement, depth)
            })?,
            Tag::Data | Tag::Ctor | Tag::Con | Tag::HitElim | Tag::HTrans | Tag::HParam => self
                .map_hit(node, |arena, child, binds| {
                    arena.instantiate_top(child, replacement, depth + binds)
                })?,
            Tag::Var => {
                if node.a == depth {
                    self.shift(replacement, 0, depth, depth + 1)?
                } else if node.a > depth {
                    self.var(node.a - 1)
                } else {
                    id
                }
            }
            Tag::Pi | Tag::Sigma => {
                let a = self.instantiate_top(node.a, replacement, depth)?;
                let b = self.instantiate_top(node.b, replacement, depth + 1)?;
                if node.tag == Tag::Pi {
                    self.pi(a, b)
                } else {
                    self.sigma(a, b)
                }
            }
            Tag::Lam => {
                let body = self.instantiate_top(node.a, replacement, depth + 1)?;
                self.lam(body)
            }
            // `PathLam` and `HomLam` bind a dimension variable, not an
            // ordinary one: the ordinary de Bruijn depth is unchanged.
            Tag::PathLam => {
                let body = self.instantiate_top(node.a, replacement, depth)?;
                self.path_lam(body)
            }
            Tag::HomLam => {
                let body = self.instantiate_top(node.a, replacement, depth)?;
                self.hom_lam(body)
            }
            Tag::App => {
                let f = self.instantiate_top(node.a, replacement, depth)?;
                let x = self.instantiate_top(node.b, replacement, depth)?;
                self.app(f, x)
            }
            Tag::Pair => {
                let a = self.instantiate_top(node.a, replacement, depth)?;
                let b = self.instantiate_top(node.b, replacement, depth)?;
                self.pair(a, b)
            }
            Tag::Fst => {
                let inner = self.instantiate_top(node.a, replacement, depth)?;
                self.fst(inner)
            }
            Tag::Snd => {
                let inner = self.instantiate_top(node.a, replacement, depth)?;
                self.snd(inner)
            }
            Tag::Suc => {
                let inner = self.instantiate_top(node.a, replacement, depth)?;
                self.suc(inner)
            }
            Tag::Ann => {
                let t = self.instantiate_top(node.a, replacement, depth)?;
                let ty = self.instantiate_top(node.b, replacement, depth)?;
                self.ann(t, ty)
            }
            Tag::BoolElim | Tag::NatElim | Tag::TwoElim => {
                let m = self.instantiate_top(node.a, replacement, depth + 1)?;
                let y = self.instantiate_top(node.b, replacement, depth)?;
                let n = self.instantiate_top(node.c, replacement, depth)?;
                let u = self.instantiate_top(node.d, replacement, depth)?;
                match node.tag {
                    Tag::BoolElim => self.bool_elim(m, y, n, u),
                    Tag::NatElim => self.nat_elim(m, y, n, u),
                    _ => self.two_elim(m, y, n, u),
                }
            }
            Tag::PathP => {
                let f = self.instantiate_top(node.a, replacement, depth)?;
                let l = self.instantiate_top(node.b, replacement, depth)?;
                let r = self.instantiate_top(node.c, replacement, depth)?;
                self.path(f, l, r)
            }
            Tag::PathApp => {
                let p = self.instantiate_top(node.a, replacement, depth)?;
                let d = self.instantiate_top(node.b, replacement, depth)?;
                self.path_app(p, d)
            }
            Tag::Comp => {
                let f = self.instantiate_top(node.a, replacement, depth)?;
                let b = self.instantiate_top(node.b, replacement, depth)?;
                let w = self.instantiate_top(node.c, replacement, depth)?;
                self.comp(f, b, w)
            }
            Tag::Wall => {
                let face = self.instantiate_top(node.a, replacement, depth)?;
                let term = self.instantiate_top(node.b, replacement, depth)?;
                let rest = self.instantiate_top(node.c, replacement, depth)?;
                self.wall(face, term, rest)
            }
            Tag::Glue => {
                let f = self.instantiate_top(node.a, replacement, depth)?;
                let ty = self.instantiate_top(node.b, replacement, depth)?;
                let base = self.instantiate_top(node.c, replacement, depth)?;
                let equiv = self.instantiate_top(node.d, replacement, depth)?;
                self.glue_type(f, ty, base, equiv)
            }
            Tag::GlueElem => {
                let f = self.instantiate_top(node.a, replacement, depth)?;
                let t = self.instantiate_top(node.b, replacement, depth)?;
                let a = self.instantiate_top(node.c, replacement, depth)?;
                self.glue_elem(f, t, a)
            }
            Tag::Unglue => {
                let inner = self.instantiate_top(node.a, replacement, depth)?;
                self.unglue(inner)
            }
            Tag::Le => {
                let a = self.instantiate_top(node.a, replacement, depth)?;
                let b = self.instantiate_top(node.b, replacement, depth)?;
                self.le(a, b)
            }
            Tag::EmptyElim => {
                let ty = self.instantiate_top(node.a, replacement, depth)?;
                let proof = self.instantiate_top(node.b, replacement, depth)?;
                self.empty_elim(ty, proof)
            }
            Tag::Hom => {
                let ty = self.instantiate_top(node.a, replacement, depth)?;
                let l = self.instantiate_top(node.b, replacement, depth)?;
                let r = self.instantiate_top(node.c, replacement, depth)?;
                self.hom(ty, l, r)
            }
            Tag::HomApp => {
                let h = self.instantiate_top(node.a, replacement, depth)?;
                let d = self.instantiate_top(node.b, replacement, depth)?;
                self.hom_app(h, d)
            }
            Tag::Vertex => {
                let d = self.instantiate_top(node.a, replacement, depth)?;
                self.vertex(d)
            }
            Tag::D0
            | Tag::D1
            | Tag::DVar
            | Tag::DAnd
            | Tag::DOr
            | Tag::DNot
            | Tag::FaceTop
            | Tag::FaceBot
            | Tag::FaceEq
            | Tag::FaceAnd
            | Tag::FaceOr
            | Tag::FaceNot
            | Tag::WallsEmpty
            | Tag::Univ
            | Tag::Bool
            | Tag::True
            | Tag::False
            | Tag::Global
            | Tag::Nat
            | Tag::Zero
            | Tag::Two
            | Tag::Two0
            | Tag::Two1
            | Tag::DimsNil
            | Tag::TermsNil
            | Tag::TopeTop
            | Tag::TopeBot
            | Tag::DimsCons
            | Tag::TopeLe
            | Tag::TopeAnd
            | Tag::TopeOr
            | Tag::Ext
            | Tag::ExtLam
            | Tag::ExtApp
            | Tag::Empty => id,
        };
        Ok(rebuilt)
    }

    /// Shift free variables at or above `cutoff` by `by`.
    ///
    /// Used to weaken a term under a new binder without substitution.
    pub(crate) fn shift(
        &mut self,
        id: TermId,
        cutoff: u32,
        by: u32,
        depth: u32,
    ) -> Result<TermId, Failure> {
        if by == 0 {
            return Ok(id);
        }
        crate::core::check_depth(depth)?;
        let node = self.node(id);
        if matches!(node.tag, Tag::Ext | Tag::ExtLam | Tag::ExtApp) {
            return self.map_ext(node, |arena, child| {
                arena.shift(child, cutoff, by, depth + 1)
            });
        }
        let rebuilt = match node.tag {
            Tag::TExt => {
                let inner = cutoff + node.a;
                let phi = self.shift(node.b, inner, by, depth + 1)?;
                let family = self.shift(node.c, inner, by, depth + 1)?;
                let walls = self.shift(node.d, inner, by, depth + 1)?;
                self.text(node.a, phi, family, walls)
            }
            Tag::TExtLam => {
                let inner = cutoff + node.a;
                let body = self.shift(node.b, inner, by, depth + 1)?;
                self.text_lam(node.a, body)
            }
            Tag::TExtApp => {
                let function = self.shift(node.a, cutoff, by, depth + 1)?;
                let args = self.shift(node.b, cutoff, by, depth + 1)?;
                self.text_app(function, args)
            }
            Tag::TermsCons => {
                let head = self.shift(node.a, cutoff, by, depth + 1)?;
                let tail = self.shift(node.b, cutoff, by, depth + 1)?;
                self.terms_cons(head, tail)
            }

            Tag::Var => {
                if node.a >= cutoff {
                    self.var(node.a + by)
                } else {
                    id
                }
            }
            Tag::Pi => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff + 1, by, depth + 1)?;
                self.pi(a, b)
            }
            Tag::Lam => {
                let body = self.shift(node.a, cutoff + 1, by, depth + 1)?;
                self.lam(body)
            }
            Tag::Sigma => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff + 1, by, depth + 1)?;
                self.sigma(a, b)
            }
            Tag::App => {
                let f = self.shift(node.a, cutoff, by, depth + 1)?;
                let x = self.shift(node.b, cutoff, by, depth + 1)?;
                self.app(f, x)
            }
            Tag::Pair => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                self.pair(a, b)
            }
            Tag::Fst => {
                let inner = self.shift(node.a, cutoff, by, depth + 1)?;
                self.fst(inner)
            }
            Tag::Snd => {
                let inner = self.shift(node.a, cutoff, by, depth + 1)?;
                self.snd(inner)
            }
            Tag::Suc => {
                let inner = self.shift(node.a, cutoff, by, depth + 1)?;
                self.suc(inner)
            }
            Tag::Ann => {
                let t = self.shift(node.a, cutoff, by, depth + 1)?;
                let ty = self.shift(node.b, cutoff, by, depth + 1)?;
                self.ann(t, ty)
            }
            Tag::BoolElim => {
                let m = self.shift(node.a, cutoff + 1, by, depth + 1)?;
                let y = self.shift(node.b, cutoff, by, depth + 1)?;
                let n = self.shift(node.c, cutoff, by, depth + 1)?;
                let u = self.shift(node.d, cutoff, by, depth + 1)?;
                self.bool_elim(m, y, n, u)
            }
            Tag::NatElim => {
                let m = self.shift(node.a, cutoff + 1, by, depth + 1)?;
                let z = self.shift(node.b, cutoff, by, depth + 1)?;
                let s = self.shift(node.c, cutoff, by, depth + 1)?;
                let u = self.shift(node.d, cutoff, by, depth + 1)?;
                self.nat_elim(m, z, s, u)
            }
            Tag::D0 | Tag::D1 | Tag::DVar => id,
            Tag::DAnd => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                self.dand(a, b)
            }
            Tag::DOr => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                self.dor(a, b)
            }
            Tag::DNot => {
                let inner = self.shift(node.a, cutoff, by, depth + 1)?;
                self.dnot(inner)
            }
            Tag::PathP => {
                let f = self.shift(node.a, cutoff, by, depth + 1)?;
                let l = self.shift(node.b, cutoff, by, depth + 1)?;
                let r = self.shift(node.c, cutoff, by, depth + 1)?;
                self.path(f, l, r)
            }
            Tag::PathLam => {
                let body = self.shift(node.a, cutoff, by, depth + 1)?;
                self.path_lam(body)
            }
            Tag::PathApp => {
                let p = self.shift(node.a, cutoff, by, depth + 1)?;
                let d = self.shift(node.b, cutoff, by, depth + 1)?;
                self.path_app(p, d)
            }
            Tag::FaceTop | Tag::FaceBot | Tag::WallsEmpty | Tag::FaceEq => id,
            Tag::FaceAnd => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                self.face_and(a, b)
            }
            Tag::FaceOr => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                self.face_or(a, b)
            }
            Tag::FaceNot => {
                let inner = self.shift(node.a, cutoff, by, depth + 1)?;
                self.face_not(inner)
            }
            Tag::Comp => {
                let f = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                let w = self.shift(node.c, cutoff, by, depth + 1)?;
                self.comp(f, b, w)
            }
            Tag::Wall => {
                let face = self.shift(node.a, cutoff, by, depth + 1)?;
                let term = self.shift(node.b, cutoff, by, depth + 1)?;
                let rest = self.shift(node.c, cutoff, by, depth + 1)?;
                self.wall(face, term, rest)
            }
            Tag::Glue => {
                let f = self.shift(node.a, cutoff, by, depth + 1)?;
                let ty = self.shift(node.b, cutoff, by, depth + 1)?;
                let base = self.shift(node.c, cutoff, by, depth + 1)?;
                let equiv = self.shift(node.d, cutoff, by, depth + 1)?;
                self.glue_type(f, ty, base, equiv)
            }
            Tag::GlueElem => {
                let f = self.shift(node.a, cutoff, by, depth + 1)?;
                let t = self.shift(node.b, cutoff, by, depth + 1)?;
                let a = self.shift(node.c, cutoff, by, depth + 1)?;
                self.glue_elem(f, t, a)
            }
            Tag::Unglue => {
                let inner = self.shift(node.a, cutoff, by, depth + 1)?;
                self.unglue(inner)
            }
            Tag::Two | Tag::Two0 | Tag::Two1 | Tag::Empty => id,
            Tag::TwoElim => {
                let m = self.shift(node.a, cutoff + 1, by, depth + 1)?;
                let z = self.shift(node.b, cutoff, by, depth + 1)?;
                let o = self.shift(node.c, cutoff, by, depth + 1)?;
                let at = self.shift(node.d, cutoff, by, depth + 1)?;
                self.two_elim(m, z, o, at)
            }
            Tag::Le => {
                let a = self.shift(node.a, cutoff, by, depth + 1)?;
                let b = self.shift(node.b, cutoff, by, depth + 1)?;
                self.le(a, b)
            }
            Tag::EmptyElim => {
                let ty = self.shift(node.a, cutoff, by, depth + 1)?;
                let proof = self.shift(node.b, cutoff, by, depth + 1)?;
                self.empty_elim(ty, proof)
            }
            Tag::Hom => {
                let ty = self.shift(node.a, cutoff, by, depth + 1)?;
                let l = self.shift(node.b, cutoff, by, depth + 1)?;
                let r = self.shift(node.c, cutoff, by, depth + 1)?;
                self.hom(ty, l, r)
            }
            Tag::HomLam => {
                let body = self.shift(node.a, cutoff, by, depth + 1)?;
                self.hom_lam(body)
            }
            Tag::HomApp => {
                let h = self.shift(node.a, cutoff, by, depth + 1)?;
                let d = self.shift(node.b, cutoff, by, depth + 1)?;
                self.hom_app(h, d)
            }
            Tag::Vertex => {
                let d = self.shift(node.a, cutoff, by, depth + 1)?;
                self.vertex(d)
            }
            Tag::RecOr | Tag::SRecOr | Tag::FSplit => {
                self.map_ext(node, |arena, child| arena.shift(child, cutoff, by, depth))?
            }
            Tag::Data | Tag::Ctor | Tag::Con | Tag::HitElim | Tag::HTrans | Tag::HParam => self
                .map_hit(node, |arena, child, binds| {
                    arena.shift(child, cutoff + binds, by, depth + 1)
                })?,
            Tag::Univ
            | Tag::Bool
            | Tag::True
            | Tag::False
            | Tag::Global
            | Tag::Nat
            | Tag::Zero
            | Tag::DimsNil
            | Tag::TermsNil
            | Tag::TopeTop
            | Tag::TopeBot
            | Tag::DimsCons
            | Tag::TopeLe
            | Tag::TopeAnd
            | Tag::TopeOr
            | Tag::Ext
            | Tag::ExtLam
            | Tag::ExtApp => id,
        };
        Ok(rebuilt)
    }

    /// Replace variable `index` (counted from the current binder) by
    /// `replacement`, keeping the binder structure intact.
    ///
    /// `replacement` is a term in the same context as the variable.
    pub(crate) fn subst_at(
        &mut self,
        id: TermId,
        index: u32,
        replacement: TermId,
        depth: u32,
    ) -> Result<TermId, Failure> {
        crate::core::check_depth(depth)?;
        let node = self.node(id);
        if matches!(node.tag, Tag::Ext | Tag::ExtLam | Tag::ExtApp) {
            return self.map_ext(node, |arena, child| {
                arena.subst_at(child, index, replacement, depth)
            });
        }
        let rebuilt = match node.tag {
            Tag::TExtLam => {
                let inner = depth + node.a;
                let body = self.subst_at(node.b, index, replacement, inner)?;
                self.text_lam(node.a, body)
            }
            Tag::TExtApp => {
                let function = self.subst_at(node.a, index, replacement, depth)?;
                let args = self.subst_at(node.b, index, replacement, depth)?;
                self.text_app(function, args)
            }
            Tag::TermsCons => {
                let head = self.subst_at(node.a, index, replacement, depth)?;
                let tail = self.subst_at(node.b, index, replacement, depth)?;
                self.terms_cons(head, tail)
            }
            Tag::TExt => {
                let inner = depth + node.a;
                let phi = self.subst_at(node.b, index, replacement, inner)?;
                let family = self.subst_at(node.c, index, replacement, inner)?;
                let walls = self.subst_at(node.d, index, replacement, inner)?;
                self.text(node.a, phi, family, walls)
            }

            Tag::Var => {
                if node.a == index + depth {
                    self.shift(replacement, 0, depth, depth + 1)?
                } else {
                    id
                }
            }
            Tag::Pi => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth + 1)?;
                self.pi(a, b)
            }
            Tag::Lam => {
                let body = self.subst_at(node.a, index, replacement, depth + 1)?;
                self.lam(body)
            }
            Tag::Sigma => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth + 1)?;
                self.sigma(a, b)
            }
            Tag::App => {
                let f = self.subst_at(node.a, index, replacement, depth)?;
                let x = self.subst_at(node.b, index, replacement, depth)?;
                self.app(f, x)
            }
            Tag::Pair => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                self.pair(a, b)
            }
            Tag::Fst => {
                let inner = self.subst_at(node.a, index, replacement, depth)?;
                self.fst(inner)
            }
            Tag::Snd => {
                let inner = self.subst_at(node.a, index, replacement, depth)?;
                self.snd(inner)
            }
            Tag::Suc => {
                let inner = self.subst_at(node.a, index, replacement, depth)?;
                self.suc(inner)
            }
            Tag::Ann => {
                let t = self.subst_at(node.a, index, replacement, depth)?;
                let ty = self.subst_at(node.b, index, replacement, depth)?;
                self.ann(t, ty)
            }
            Tag::BoolElim => {
                let m = self.subst_at(node.a, index, replacement, depth + 1)?;
                let y = self.subst_at(node.b, index, replacement, depth)?;
                let n = self.subst_at(node.c, index, replacement, depth)?;
                let u = self.subst_at(node.d, index, replacement, depth)?;
                self.bool_elim(m, y, n, u)
            }
            Tag::NatElim => {
                let m = self.subst_at(node.a, index, replacement, depth + 1)?;
                let z = self.subst_at(node.b, index, replacement, depth)?;
                let s = self.subst_at(node.c, index, replacement, depth)?;
                let u = self.subst_at(node.d, index, replacement, depth)?;
                self.nat_elim(m, z, s, u)
            }
            Tag::D0 | Tag::D1 | Tag::DVar => id,
            Tag::DAnd => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                self.dand(a, b)
            }
            Tag::DOr => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                self.dor(a, b)
            }
            Tag::DNot => {
                let inner = self.subst_at(node.a, index, replacement, depth)?;
                self.dnot(inner)
            }
            Tag::PathP => {
                let f = self.subst_at(node.a, index, replacement, depth)?;
                let l = self.subst_at(node.b, index, replacement, depth)?;
                let r = self.subst_at(node.c, index, replacement, depth)?;
                self.path(f, l, r)
            }
            Tag::PathLam => {
                let body = self.subst_at(node.a, index, replacement, depth)?;
                self.path_lam(body)
            }
            Tag::PathApp => {
                let p = self.subst_at(node.a, index, replacement, depth)?;
                let d = self.subst_at(node.b, index, replacement, depth)?;
                self.path_app(p, d)
            }
            Tag::FaceTop | Tag::FaceBot | Tag::WallsEmpty | Tag::FaceEq => id,
            Tag::FaceAnd => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                self.face_and(a, b)
            }
            Tag::FaceOr => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                self.face_or(a, b)
            }
            Tag::FaceNot => {
                let inner = self.subst_at(node.a, index, replacement, depth)?;
                self.face_not(inner)
            }
            Tag::Comp => {
                let f = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                let w = self.subst_at(node.c, index, replacement, depth)?;
                self.comp(f, b, w)
            }
            Tag::Wall => {
                let face = self.subst_at(node.a, index, replacement, depth)?;
                let term = self.subst_at(node.b, index, replacement, depth)?;
                let rest = self.subst_at(node.c, index, replacement, depth)?;
                self.wall(face, term, rest)
            }
            Tag::Glue => {
                let f = self.subst_at(node.a, index, replacement, depth)?;
                let ty = self.subst_at(node.b, index, replacement, depth)?;
                let base = self.subst_at(node.c, index, replacement, depth)?;
                let equiv = self.subst_at(node.d, index, replacement, depth)?;
                self.glue_type(f, ty, base, equiv)
            }
            Tag::GlueElem => {
                let f = self.subst_at(node.a, index, replacement, depth)?;
                let t = self.subst_at(node.b, index, replacement, depth)?;
                let a = self.subst_at(node.c, index, replacement, depth)?;
                self.glue_elem(f, t, a)
            }
            Tag::Unglue => {
                let inner = self.subst_at(node.a, index, replacement, depth)?;
                self.unglue(inner)
            }
            Tag::Two | Tag::Two0 | Tag::Two1 | Tag::Empty => id,
            Tag::TwoElim => {
                let m = self.subst_at(node.a, index, replacement, depth + 1)?;
                let z = self.subst_at(node.b, index, replacement, depth)?;
                let o = self.subst_at(node.c, index, replacement, depth)?;
                let at = self.subst_at(node.d, index, replacement, depth)?;
                self.two_elim(m, z, o, at)
            }
            Tag::Le => {
                let a = self.subst_at(node.a, index, replacement, depth)?;
                let b = self.subst_at(node.b, index, replacement, depth)?;
                self.le(a, b)
            }
            Tag::EmptyElim => {
                let ty = self.subst_at(node.a, index, replacement, depth)?;
                let proof = self.subst_at(node.b, index, replacement, depth)?;
                self.empty_elim(ty, proof)
            }
            Tag::Hom => {
                let ty = self.subst_at(node.a, index, replacement, depth)?;
                let l = self.subst_at(node.b, index, replacement, depth)?;
                let r = self.subst_at(node.c, index, replacement, depth)?;
                self.hom(ty, l, r)
            }
            Tag::HomLam => {
                let body = self.subst_at(node.a, index, replacement, depth)?;
                self.hom_lam(body)
            }
            Tag::HomApp => {
                let h = self.subst_at(node.a, index, replacement, depth)?;
                let d = self.subst_at(node.b, index, replacement, depth)?;
                self.hom_app(h, d)
            }
            Tag::Vertex => {
                let d = self.subst_at(node.a, index, replacement, depth)?;
                self.vertex(d)
            }
            Tag::RecOr | Tag::SRecOr | Tag::FSplit => self.map_ext(node, |arena, child| {
                arena.subst_at(child, index, replacement, depth)
            })?,
            Tag::Data | Tag::Ctor | Tag::Con | Tag::HitElim | Tag::HTrans | Tag::HParam => self
                .map_hit(node, |arena, child, binds| {
                    arena.subst_at(child, index, replacement, depth + binds)
                })?,
            Tag::Univ
            | Tag::Bool
            | Tag::True
            | Tag::False
            | Tag::Global
            | Tag::Nat
            | Tag::Zero
            | Tag::DimsNil
            | Tag::TermsNil
            | Tag::TopeTop
            | Tag::TopeBot
            | Tag::DimsCons
            | Tag::TopeLe
            | Tag::TopeAnd
            | Tag::TopeOr
            | Tag::Ext
            | Tag::ExtLam
            | Tag::ExtApp => id,
        };
        Ok(rebuilt)
    }
    /// Map the children of an extension node with one ordinary traversal.
    ///
    /// Extension types and abstractions bind directed dimensions, not ordinary
    /// variables, so the ordinary de Bruijn depth is unchanged underneath them.
    fn map_ext(
        &mut self,
        node: Node,
        mut f: impl FnMut(&mut Arena, TermId) -> Result<TermId, Failure>,
    ) -> Result<TermId, Failure> {
        let mut fields = [node.a, node.b, node.c, node.d];
        let arity = node.tag.arity();
        for (slot, field) in fields.iter_mut().enumerate().take(arity) {
            if node.tag.is_child(slot) {
                *field = f(self, *field)?;
            }
        }
        Ok(self.intern(Node::new(
            node.tag, fields[0], fields[1], fields[2], fields[3],
        )))
    }
}

/// Guard used when a caller violates an internal invariant.
pub(crate) fn internal(message: &'static str) -> Failure {
    Failure::new(Kind::InternalFault, "IN.1", message)
}

#[cfg(test)]
mod dimension_tests {
    use super::*;

    #[test]
    fn shift_dim_moves_free_dimension_indices() {
        let mut arena = Arena::new();
        let variable = arena.dvar(0);
        let shifted = arena.shift_dim(variable, 0, 1, 0).expect("shift");
        let expected = arena.dvar(1);
        assert_eq!(shifted, expected);
        let face = arena.face_eq(0, 0);
        let shifted = arena.shift_dim(face, 0, 1, 0).expect("shift face");
        let expected = arena.face_eq(1, 0);
        assert_eq!(shifted, expected);
    }

    #[test]
    fn shift_dim_crosses_a_binder() {
        let mut arena = Arena::new();
        let family = arena.dvar(0);
        let endpoint = arena.dvar(0);
        let path = arena.path(family, endpoint, endpoint);
        let shifted = arena.shift_dim(path, 0, 1, 0).expect("shift path");
        let endpoint = arena.dvar(1);
        let expected = arena.path(family, endpoint, endpoint);
        assert_eq!(shifted, expected);
    }

    #[test]
    fn swap_dim01_swaps_under_a_binder() {
        let mut arena = Arena::new();
        let left = arena.face_eq(0, 0);
        let right = arena.face_eq(1, 1);
        let face = arena.face_and(left, right);
        let swapped = arena.swap_dim01(face, 0, 0).expect("swap");
        let left = arena.face_eq(1, 0);
        let right = arena.face_eq(0, 1);
        let expected = arena.face_and(left, right);
        assert_eq!(swapped, expected);
    }

    #[test]
    fn instantiate_top_removes_the_outer_binder() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let replacement = arena.true_();
        let body = arena.var(1);
        let outer = arena.pi(bool_ty, body);
        let result = arena
            .instantiate_top(outer, replacement, 0)
            .expect("instantiate");
        let expected = arena.pi(bool_ty, replacement);
        assert_eq!(result, expected);
    }

    #[test]
    fn instantiate_top_keeps_the_inner_binder() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let replacement = arena.true_();
        let body = arena.var(0);
        let term = arena.pi(bool_ty, body);
        let result = arena
            .instantiate_top(term, replacement, 0)
            .expect("instantiate");
        assert_eq!(result, term);
    }

    #[test]
    fn instantiate_top_lowers_deeper_free_variables() {
        let mut arena = Arena::new();
        let bool_ty = arena.bool_ty();
        let replacement = arena.true_();
        let body = arena.var(2);
        let term = arena.pi(bool_ty, body);
        let result = arena
            .instantiate_top(term, replacement, 0)
            .expect("instantiate");
        let body = arena.var(1);
        let expected = arena.pi(bool_ty, body);
        assert_eq!(result, expected);
    }
}
