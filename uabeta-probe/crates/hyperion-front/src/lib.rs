//! Untrusted surface language for Hyperion-TT.
//!
//! The elaborator emits a core package; every package is checked again by
//! `hyperion_kernel::replay` from an empty snapshot. Nothing here is trusted.

use std::collections::HashMap;

use hyperion_kernel::{FORMAT_VERSION, RULE_VERSION};

mod decl;

pub use decl::Obligation;

/// A parsed s-expression.
#[derive(Debug, Clone)]
pub enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn substitute_name(sexp: &Sexp, name: &str, replacement: &Sexp) -> Sexp {
    match sexp {
        Sexp::Atom(atom) if atom == name => replacement.clone(),
        Sexp::Atom(atom) => Sexp::Atom(atom.clone()),
        Sexp::List(items) => Sexp::List(
            items
                .iter()
                .map(|item| substitute_name(item, name, replacement))
                .collect(),
        ),
    }
}

/// Deepest list nesting the parser accepts; the kernel's own recursion limit
/// (`MAX_DEPTH`) is the same, so nothing deeper could be checked anyway.
const MAX_NESTING: usize = 256;

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            bytes: text.as_bytes(),
            pos: 0,
            depth: 0,
        }
    }

    fn skip(&mut self) {
        loop {
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b';' {
                while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else {
                break;
            }
        }
    }

    fn parse(&mut self) -> Result<Vec<Sexp>, String> {
        let mut out = Vec::new();
        loop {
            self.skip();
            if self.pos >= self.bytes.len() {
                break;
            }
            out.push(self.sexp()?);
        }
        Ok(out)
    }

    fn sexp(&mut self) -> Result<Sexp, String> {
        self.skip();
        if self.pos >= self.bytes.len() {
            return Err("unexpected end of input".to_owned());
        }
        match self.bytes[self.pos] {
            b'(' => {
                if self.depth >= MAX_NESTING {
                    return Err(format!("lists nested deeper than {MAX_NESTING}"));
                }
                self.pos += 1;
                self.depth += 1;
                let mut items = Vec::new();
                loop {
                    self.skip();
                    if self.pos >= self.bytes.len() {
                        return Err("unclosed list".to_owned());
                    }
                    if self.bytes[self.pos] == b')' {
                        self.pos += 1;
                        self.depth -= 1;
                        return Ok(Sexp::List(items));
                    }
                    items.push(self.sexp()?);
                }
            }
            b')' => Err(format!("unexpected ')' at byte {}", self.pos)),
            _ => {
                let start = self.pos;
                while self.pos < self.bytes.len()
                    && !self.bytes[self.pos].is_ascii_whitespace()
                    && self.bytes[self.pos] != b'('
                    && self.bytes[self.pos] != b')'
                    && self.bytes[self.pos] != b';'
                {
                    self.pos += 1;
                }
                if start == self.pos {
                    return Err(format!("expected a token at byte {start}"));
                }
                Ok(Sexp::Atom(
                    String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned(),
                ))
            }
        }
    }
}

/// Parse a source text into top-level forms.
pub fn parse(text: &str) -> Result<Vec<Sexp>, String> {
    Parser::new(text).parse()
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Node {
    tag: u8,
    fields: [u32; 4],
}

struct Elab {
    nodes: Vec<Node>,
    table: HashMap<Node, u32>,
    globals: HashMap<String, u32>,
    ord: Vec<String>,
    dim: Vec<String>,
    fresh: u32,
    /// Global index of the first declaration of this package: non-zero when
    /// the package is appended to an existing snapshot.
    base: u32,
    /// Constructor names of each higher inductive type, in order.
    hits: HashMap<String, Vec<String>>,
}

impl Elab {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            table: HashMap::new(),
            globals: HashMap::new(),
            ord: Vec::new(),
            dim: Vec::new(),
            fresh: 0,
            base: 0,
            hits: HashMap::new(),
        }
    }

    fn fresh_name(&mut self) -> String {
        self.fresh += 1;
        format!("#j{}", self.fresh)
    }

    /// The face formula `dim = end` for an arbitrary dimension term.
    fn face_eq_term(&mut self, dim: u32, end: bool) -> u32 {
        let node = self.nodes[dim as usize];
        match node.tag {
            19 => self.intern(if end { 29 } else { 28 }, &[]),
            20 => self.intern(if end { 28 } else { 29 }, &[]),
            24 => {
                let inner = node.fields[0];
                self.face_eq_term(inner, !end)
            }
            22 => {
                let (a, b) = (node.fields[0], node.fields[1]);
                if end {
                    let left = self.face_eq_term(a, true);
                    let right = self.face_eq_term(b, true);
                    self.intern(31, &[left, right])
                } else {
                    let left = self.face_eq_term(a, false);
                    let right = self.face_eq_term(b, false);
                    self.intern(32, &[left, right])
                }
            }
            23 => {
                let (a, b) = (node.fields[0], node.fields[1]);
                if end {
                    let left = self.face_eq_term(a, true);
                    let right = self.face_eq_term(b, true);
                    self.intern(32, &[left, right])
                } else {
                    let left = self.face_eq_term(a, false);
                    let right = self.face_eq_term(b, false);
                    self.intern(31, &[left, right])
                }
            }
            21 => self.intern(30, &[node.fields[0], u32::from(end)]),
            _ => 29,
        }
    }

    fn intern(&mut self, tag: u8, fields: &[u32]) -> u32 {
        let mut slots = [0u32; 4];
        slots[..fields.len()].copy_from_slice(fields);
        let node = Node { tag, fields: slots };
        if let Some(&id) = self.table.get(&node) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.table.insert(node, id);
        id
    }

    fn atom<'a>(&self, sexp: &'a Sexp, what: &str) -> Result<&'a str, String> {
        match sexp {
            Sexp::Atom(name) => Ok(name),
            _ => Err(format!("expected {what}")),
        }
    }

    fn list<'a>(&self, sexp: &'a Sexp, what: &str) -> Result<&'a [Sexp], String> {
        match sexp {
            Sexp::List(items) => Ok(items),
            _ => Err(format!("expected {what}")),
        }
    }

    fn number(&self, sexp: &Sexp, what: &str) -> Result<u32, String> {
        let atom = self.atom(sexp, what)?;
        atom.parse::<u32>()
            .map_err(|_| format!("expected a number for {what}, got {atom}"))
    }

    fn lookup_ord(&self, name: &str) -> Option<u32> {
        self.ord
            .iter()
            .rev()
            .position(|bound| bound == name)
            .map(|index| index as u32)
    }

    fn lookup_dim(&self, name: &str) -> Option<u32> {
        self.dim
            .iter()
            .rev()
            .position(|bound| bound == name)
            .map(|index| index as u32)
    }

    fn term(&mut self, sexp: &Sexp) -> Result<u32, String> {
        match sexp {
            Sexp::Atom(name) => match name.as_str() {
                "Bool" => Ok(self.intern(1, &[])),
                "true" => Ok(self.intern(2, &[])),
                "false" => Ok(self.intern(3, &[])),
                "Nat" => Ok(self.intern(13, &[])),
                "zero" => Ok(self.intern(14, &[])),
                "Two" => Ok(self.intern(40, &[])),
                "two0" => Ok(self.intern(41, &[])),
                "two1" => Ok(self.intern(42, &[])),
                "Empty" => Ok(self.intern(45, &[])),
                _ => {
                    if let Some(index) = self.lookup_ord(name) {
                        Ok(self.intern(4, &[index]))
                    } else if let Some(index) = self.globals.get(name) {
                        Ok(self.intern(5, &[*index]))
                    } else {
                        Err(format!("unbound variable {name}"))
                    }
                }
            },
            Sexp::List(items) => {
                let head = items
                    .first()
                    .ok_or_else(|| "empty term".to_owned())
                    .and_then(|head| self.atom(head, "a term head"))?
                    .to_owned();
                need_items(items, &head, term_arity(&head))?;
                match head.as_str() {
                    "U" => {
                        let level = self.number(&items[1], "universe level")?;
                        Ok(self.intern(0, &[level]))
                    }
                    "pi" => self.binder_term(&items[1..], 6),
                    "sigma" => self.binder_term(&items[1..], 9),
                    "lam" => {
                        let (name, _) = self.binder(&items[1], false)?;
                        self.ord.push(name);
                        let body = self.term(&items[2]);
                        self.ord.pop();
                        Ok(self.intern(7, &[body?]))
                    }
                    "app" => {
                        let f = self.term(&items[1])?;
                        let a = self.term(&items[2])?;
                        Ok(self.intern(8, &[f, a]))
                    }
                    "pair" => {
                        let a = self.term(&items[1])?;
                        let b = self.term(&items[2])?;
                        Ok(self.intern(10, &[a, b]))
                    }
                    "fst" => {
                        let inner = self.term(&items[1])?;
                        Ok(self.intern(11, &[inner]))
                    }
                    "snd" => {
                        let inner = self.term(&items[1])?;
                        Ok(self.intern(12, &[inner]))
                    }
                    "suc" => {
                        let inner = self.term(&items[1])?;
                        Ok(self.intern(15, &[inner]))
                    }
                    "ann" => {
                        let t = self.term(&items[1])?;
                        let ty = self.term(&items[2])?;
                        Ok(self.intern(18, &[t, ty]))
                    }
                    "bool-elim" => {
                        let (name, _) = self.binder(&items[1], false)?;
                        self.ord.push(name);
                        let motive = self.term(&items[2]);
                        self.ord.pop();
                        let yes = self.term(&items[3])?;
                        let no = self.term(&items[4])?;
                        let at = self.term(&items[5])?;
                        Ok(self.intern(16, &[motive?, yes, no, at]))
                    }
                    "nat-elim" => {
                        let (name, _) = self.binder(&items[1], false)?;
                        self.ord.push(name);
                        let motive = self.term(&items[2]);
                        self.ord.pop();
                        let zero = self.term(&items[3])?;
                        let step = self.term(&items[4])?;
                        let at = self.term(&items[5])?;
                        Ok(self.intern(17, &[motive?, zero, step, at]))
                    }
                    "path" => {
                        let (name, _) = self.binder(&items[1], true)?;
                        self.dim.push(name);
                        let family = self.term(&items[2]);
                        self.dim.pop();
                        let left = self.term(&items[3])?;
                        let right = self.term(&items[4])?;
                        Ok(self.intern(25, &[family?, left, right]))
                    }
                    "plam" => {
                        let (name, _) = self.binder(&items[1], true)?;
                        self.dim.push(name);
                        let body = self.term(&items[2]);
                        self.dim.pop();
                        Ok(self.intern(26, &[body?]))
                    }
                    "papp" => {
                        let path = self.term(&items[1])?;
                        let dim = self.dimension(&items[2])?;
                        Ok(self.intern(27, &[path, dim]))
                    }
                    "two-elim" => {
                        let (name, _) = self.binder(&items[1], false)?;
                        self.ord.push(name);
                        let motive = self.term(&items[2]);
                        self.ord.pop();
                        let case0 = self.term(&items[3])?;
                        let case1 = self.term(&items[4])?;
                        let at = self.term(&items[5])?;
                        Ok(self.intern(43, &[motive?, case0, case1, at]))
                    }
                    "le" => {
                        let a = self.term(&items[1])?;
                        let b = self.term(&items[2])?;
                        Ok(self.intern(44, &[a, b]))
                    }
                    "empty-elim" => {
                        let ty = self.term(&items[1])?;
                        let proof = self.term(&items[2])?;
                        Ok(self.intern(46, &[ty, proof]))
                    }
                    "hom" => {
                        let ty = self.term(&items[1])?;
                        let left = self.term(&items[2])?;
                        let right = self.term(&items[3])?;
                        Ok(self.intern(47, &[ty, left, right]))
                    }
                    "hom-lam" => {
                        let (name, _) = self.binder(&items[1], true)?;
                        self.dim.push(name);
                        let body = self.term(&items[2]);
                        self.dim.pop();
                        Ok(self.intern(48, &[body?]))
                    }
                    "hom-app" => {
                        let hom = self.term(&items[1])?;
                        let dim = self.dimension(&items[2])?;
                        Ok(self.intern(49, &[hom, dim]))
                    }
                    "vertex" => {
                        let dim = self.dimension(&items[1])?;
                        Ok(self.intern(50, &[dim]))
                    }
                    "ext" => {
                        // (ext (i j ...) phi family walls)
                        let names = self.shape_binder(&items[1])?;
                        for name in &names {
                            self.dim.push(name.clone());
                        }
                        let phi = self.tope(&items[2]);
                        let family = self.term(&items[3]);
                        let walls = self.tope_walls(&items[4]);
                        for _ in &names {
                            self.dim.pop();
                        }
                        Ok(self.intern(51, &[names.len() as u32, phi?, family?, walls?]))
                    }
                    "ext-lam" => {
                        let names = self.shape_binder(&items[1])?;
                        for name in &names {
                            self.dim.push(name.clone());
                        }
                        let body = self.term(&items[2]);
                        for _ in &names {
                            self.dim.pop();
                        }
                        Ok(self.intern(52, &[names.len() as u32, body?]))
                    }
                    "srec-or" => {
                        // (srec-or phi psi a b): shape tope-disjunction elimination.
                        let phi = self.tope_shape(&items[1])?;
                        let psi = self.tope_shape(&items[2])?;
                        let a = self.term(&items[3])?;
                        let b = self.term(&items[4])?;
                        Ok(self.intern(67, &[phi, psi, a, b]))
                    }
                    "rec-or" => {
                        // (rec-or phi psi a b): tope-disjunction elimination.
                        let phi = self.tope(&items[1])?;
                        let psi = self.tope(&items[2])?;
                        let a = self.term(&items[3])?;
                        let b = self.term(&items[4])?;
                        Ok(self.intern(61, &[phi, psi, a, b]))
                    }
                    "ext-app" => {
                        let function = self.term(&items[1])?;
                        let mut dims = Vec::new();
                        for item in &items[2..] {
                            dims.push(self.dimension(item)?);
                        }
                        let mut list = self.intern(54, &[]);
                        for dim in dims.into_iter().rev() {
                            list = self.intern(55, &[dim, list]);
                        }
                        Ok(self.intern(53, &[function, list]))
                    }
                    "text" => {
                        // (text (t ...) phi family walls): shape type over Two.
                        let names = self.shape_binder(&items[1])?;
                        for name in &names {
                            self.ord.push(name.clone());
                        }
                        let phi = self.tope_shape(&items[2]);
                        let family = self.term(&items[3]);
                        let walls = self.tope_walls_shape(&items[4]);
                        for _ in &names {
                            self.ord.pop();
                        }
                        Ok(self.intern(62, &[names.len() as u32, phi?, family?, walls?]))
                    }
                    "text-lam" => {
                        let names = self.shape_binder(&items[1])?;
                        for name in &names {
                            self.ord.push(name.clone());
                        }
                        let body = self.term(&items[2]);
                        for _ in &names {
                            self.ord.pop();
                        }
                        Ok(self.intern(63, &[names.len() as u32, body?]))
                    }
                    "text-app" => {
                        let function = self.term(&items[1])?;
                        let mut list = self.intern(65, &[]);
                        let mut args = Vec::new();
                        for item in &items[2..] {
                            args.push(self.term(item)?);
                        }
                        for arg in args.into_iter().rev() {
                            list = self.intern(66, &[arg, list]);
                        }
                        Ok(self.intern(64, &[function, list]))
                    }
                    // The face is parsed last: its node must be interned after
                    // the branches, because the format requires every child to
                    // precede its parent (FMT.5).
                    "system" => {
                        let left = self.term(&items[1])?;
                        let right = self.term(&items[2])?;
                        let face = self.face(&items[3])?;
                        Ok(self.intern(68, &[left, right, face]))
                    }
                    "glue-type" => {
                        let face = self.face(&items[1])?;
                        let ty = self.term(&items[2])?;
                        let base = self.term(&items[3])?;
                        let equiv = self.term(&items[4])?;
                        Ok(self.intern(37, &[face, ty, base, equiv]))
                    }
                    "glue" => {
                        let face = self.face(&items[1])?;
                        let term = self.term(&items[2])?;
                        let base = self.term(&items[3])?;
                        Ok(self.intern(38, &[face, term, base]))
                    }
                    "unglue" => {
                        let value = self.term(&items[1])?;
                        Ok(self.intern(39, &[value]))
                    }
                    "equiv" => {
                        let forward = self.term(&items[1])?;
                        let inverse = self.term(&items[2])?;
                        Ok(self.intern(10, &[forward, inverse]))
                    }
                    "transp" => {
                        // (transp i A BASE) transports from 0 to 1;
                        // (transp (i) A START BASE) starts at START.
                        let (name, family_sexp, start_sexp, base_sexp) =
                            if let Sexp::Atom(name) = &items[1] {
                                (
                                    name.clone(),
                                    &items[2],
                                    Sexp::Atom("d0".to_owned()),
                                    &items[3],
                                )
                            } else {
                                let (name, _) = self.binder(&items[1], true)?;
                                let base = nth(items, 4, "transp")?;
                                (name, &items[2], items[3].clone(), base)
                            };
                        let fresh = self.fresh_name();
                        let replacement = Sexp::List(vec![
                            Sexp::Atom("dor".to_owned()),
                            start_sexp,
                            Sexp::Atom(fresh.clone()),
                        ]);
                        let family_sexp = substitute_name(family_sexp, &name, &replacement);
                        self.dim.push(fresh);
                        let family = self.term(&family_sexp);
                        let empty = self.intern(35, &[]);
                        self.dim.pop();
                        let base = self.term(base_sexp)?;
                        Ok(self.intern(34, &[family?, base, empty]))
                    }
                    "hcomp" => {
                        let fresh = self.fresh_name();
                        self.dim.push(fresh);
                        let ty = self.term(&items[1]);
                        let walls = self.walls(&items[3]);
                        self.dim.pop();
                        let base = self.term(&items[2])?;
                        Ok(self.intern(34, &[ty?, base, walls?]))
                    }
                    "fill" => {
                        let name = self.atom(&items[1], "a dimension variable")?.to_owned();
                        if self.lookup_dim(&name).is_none() {
                            return Err(format!("unbound dimension {name}"));
                        }
                        let fresh = self.fresh_name();
                        let replacement = Sexp::List(vec![
                            Sexp::Atom("dand".to_owned()),
                            Sexp::Atom(name.clone()),
                            Sexp::Atom(fresh.clone()),
                        ]);
                        let family_sexp = substitute_name(&items[2], &name, &replacement);
                        let walls_sexp = substitute_name(&items[4], &name, &replacement);
                        self.dim.push(fresh);
                        let family = self.term(&family_sexp);
                        let walls = self.walls(&walls_sexp);
                        let dim = self.dimension(&Sexp::Atom(name))?;
                        let face = self.face_eq_term(dim, false);
                        let base_inner = self.term(&items[3]);
                        let rest = walls?;
                        let wall = self.intern(36, &[face, base_inner?, rest]);
                        self.dim.pop();
                        let base = self.term(&items[3])?;
                        Ok(self.intern(34, &[family?, base, wall]))
                    }
                    "con" => self.con(items),
                    "hit-elim" => self.hit_elim(items),
                    "htrans" => {
                        let (name, _) = self.binder(nth(items, 1, "htrans")?, true)?;
                        self.dim.push(name);
                        let family = self.term(nth(items, 2, "htrans")?);
                        self.dim.pop();
                        let face = self.face(nth(items, 3, "htrans")?)?;
                        let base = self.term(nth(items, 4, "htrans")?)?;
                        Ok(self.intern(73, &[family?, face, base]))
                    }
                    "comp" => {
                        let (name, _) = self.binder(&items[1], true)?;
                        self.dim.push(name);
                        let family = self.term(&items[2]);
                        let walls = self.walls(&items[4]);
                        self.dim.pop();
                        let base = self.term(&items[3])?;
                        Ok(self.intern(34, &[family?, base, walls?]))
                    }
                    other => {
                        // Application of a bound variable or a global:
                        // (f a b c) parses as ((f a) b) c.
                        if self.lookup_ord(other).is_some() || self.globals.contains_key(other) {
                            let function = self.term(&Sexp::Atom(head.clone()))?;
                            let mut result = function;
                            for item in &items[1..] {
                                let argument = self.term(item)?;
                                result = self.intern(8, &[result, argument]);
                            }
                            Ok(result)
                        } else {
                            Err(format!("unknown term form {other}"))
                        }
                    }
                }
            }
        }
    }

    fn binder_term(&mut self, items: &[Sexp], tag: u8) -> Result<u32, String> {
        let (name, ty) = self.binder(&items[0], false)?;
        let ty = ty.ok_or_else(|| "binder needs a type".to_owned())?;
        let domain = self.term(ty)?;
        self.ord.push(name);
        let body = self.term(&items[1]);
        self.ord.pop();
        Ok(self.intern(tag, &[domain, body?]))
    }

    /// Parse `(x A)` or `(x)`.
    fn binder<'a>(
        &self,
        sexp: &'a Sexp,
        dimension: bool,
    ) -> Result<(String, Option<&'a Sexp>), String> {
        let items = self.list(sexp, "a binder")?;
        let name = items
            .first()
            .ok_or_else(|| "empty binder".to_owned())
            .and_then(|item| self.atom(item, "a binder name"))?
            .to_owned();
        if dimension {
            if items.len() != 1 {
                return Err(format!("dimension binder {name} must have no type"));
            }
            Ok((name, None))
        } else {
            match items.len() {
                1 => Ok((name, None)),
                2 => Ok((name, Some(&items[1]))),
                _ => Err(format!("ordinary binder {name} needs at most one type")),
            }
        }
    }

    /// Parse `(i j ...)` into dimension names for a shape binder.
    fn shape_binder(&self, sexp: &Sexp) -> Result<Vec<String>, String> {
        let items = self.list(sexp, "a shape binder")?;
        let mut names = Vec::with_capacity(items.len());
        for item in items {
            names.push(self.atom(item, "a dimension name")?.to_owned());
        }
        Ok(names)
    }

    /// Parse a tope. Unknown forms fall back to dimension terms, so that the
    /// kernel rejects them with its own rule (for example `(dnot i)`).
    fn tope(&mut self, sexp: &Sexp) -> Result<u32, String> {
        if let Sexp::List(items) = sexp
            && let Some(Sexp::Atom(head)) = items.first()
        {
            need_items(items, head, connective_arity(head))?;
            match head.as_str() {
                "tope-top" => return Ok(self.intern(57, &[])),
                "tope-bot" => return Ok(self.intern(58, &[])),
                "tope-le" => {
                    let a = self.dimension(&items[1])?;
                    let b = self.dimension(&items[2])?;
                    return Ok(self.intern(56, &[a, b]));
                }
                "tope-and" => {
                    let a = self.tope(&items[1])?;
                    let b = self.tope(&items[2])?;
                    return Ok(self.intern(59, &[a, b]));
                }
                "tope-or" => {
                    let a = self.tope(&items[1])?;
                    let b = self.tope(&items[2])?;
                    return Ok(self.intern(60, &[a, b]));
                }
                _ => {}
            }
        }
        self.dimension(sexp)
    }

    /// Parse a wall list whose faces are topes.
    fn tope_walls(&mut self, sexp: &Sexp) -> Result<u32, String> {
        match sexp {
            Sexp::Atom(name) if name == "[]" => Ok(self.intern(35, &[])),
            Sexp::List(items) => {
                let head = self.atom(
                    items.first().ok_or_else(|| "empty wall".to_owned())?,
                    "wall head",
                )?;
                if head != "wall" {
                    return Err(format!("expected wall, got {head}"));
                }
                need_items(items, "wall", 4)?;
                let face = self.tope(&items[1])?;
                let term = self.term(&items[2])?;
                let rest = self.tope_walls(&items[3])?;
                Ok(self.intern(36, &[face, term, rest]))
            }
            _ => Err("expected [] or (wall ...)".to_owned()),
        }
    }

    /// Parse a tope over shape variables: atoms are `<=` between terms.
    fn tope_shape(&mut self, sexp: &Sexp) -> Result<u32, String> {
        if let Sexp::List(items) = sexp
            && let Some(Sexp::Atom(head)) = items.first()
        {
            need_items(items, head, connective_arity(head))?;
            match head.as_str() {
                "tope-top" => return Ok(self.intern(57, &[])),
                "tope-bot" => return Ok(self.intern(58, &[])),
                "tope-le" => {
                    let a = self.term(&items[1])?;
                    let b = self.term(&items[2])?;
                    return Ok(self.intern(56, &[a, b]));
                }
                "tope-and" => {
                    let a = self.tope_shape(&items[1])?;
                    let b = self.tope_shape(&items[2])?;
                    return Ok(self.intern(59, &[a, b]));
                }
                "tope-or" => {
                    let a = self.tope_shape(&items[1])?;
                    let b = self.tope_shape(&items[2])?;
                    return Ok(self.intern(60, &[a, b]));
                }
                _ => {}
            }
        }
        self.term(sexp)
    }

    fn tope_walls_shape(&mut self, sexp: &Sexp) -> Result<u32, String> {
        match sexp {
            Sexp::Atom(name) if name == "[]" => Ok(self.intern(35, &[])),
            Sexp::List(items) => {
                let head = self.atom(
                    items.first().ok_or_else(|| "empty wall".to_owned())?,
                    "wall head",
                )?;
                if head != "wall" {
                    return Err(format!("expected wall, got {head}"));
                }
                need_items(items, "wall", 4)?;
                let face = self.tope_shape(&items[1])?;
                let term = self.term(&items[2])?;
                let rest = self.tope_walls_shape(&items[3])?;
                Ok(self.intern(36, &[face, term, rest]))
            }
            _ => Err("expected [] or (wall ...)".to_owned()),
        }
    }

    fn dimension(&mut self, sexp: &Sexp) -> Result<u32, String> {
        match sexp {
            Sexp::Atom(name) => match name.as_str() {
                "d0" => Ok(self.intern(19, &[])),
                "d1" => Ok(self.intern(20, &[])),
                other => self
                    .lookup_dim(other)
                    .map(|index| self.intern(21, &[index]))
                    .ok_or_else(|| format!("unbound dimension {other}")),
            },
            Sexp::List(items) => {
                let head = self
                    .atom(
                        items.first().ok_or_else(|| "empty dimension".to_owned())?,
                        "dimension head",
                    )?
                    .to_owned();
                need_items(items, &head, connective_arity(&head))?;
                match head.as_str() {
                    "dand" => {
                        let a = self.dimension(&items[1])?;
                        let b = self.dimension(&items[2])?;
                        Ok(self.intern(22, &[a, b]))
                    }
                    "dor" => {
                        let a = self.dimension(&items[1])?;
                        let b = self.dimension(&items[2])?;
                        Ok(self.intern(23, &[a, b]))
                    }
                    "dnot" => {
                        let inner = self.dimension(&items[1])?;
                        Ok(self.intern(24, &[inner]))
                    }
                    other => Err(format!("unknown dimension form {other}")),
                }
            }
        }
    }

    fn face(&mut self, sexp: &Sexp) -> Result<u32, String> {
        let items = self.list(sexp, "a face")?;
        let head = self
            .atom(
                items.first().ok_or_else(|| "empty face".to_owned())?,
                "face head",
            )?
            .to_owned();
        need_items(items, &head, connective_arity(&head))?;
        match head.as_str() {
            "top" => Ok(self.intern(28, &[])),
            "bot" => Ok(self.intern(29, &[])),
            "eq" => {
                let dim = self.dimension(&items[1])?;
                let end = self.number(&items[2], "an endpoint")?;
                if end > 1 {
                    return Err("endpoint must be 0 or 1".to_owned());
                }
                Ok(self.face_eq_term(dim, end == 1))
            }
            "and" => {
                let a = self.face(&items[1])?;
                let b = self.face(&items[2])?;
                Ok(self.intern(31, &[a, b]))
            }
            "or" => {
                let a = self.face(&items[1])?;
                let b = self.face(&items[2])?;
                Ok(self.intern(32, &[a, b]))
            }
            "not" => {
                let inner = self.face(&items[1])?;
                Ok(self.intern(33, &[inner]))
            }
            other => Err(format!("unknown face form {other}")),
        }
    }

    fn term_list(&mut self, items: &[u32], nil: u8, cons: u8) -> u32 {
        let mut list = self.intern(nil, &[]);
        for item in items.iter().rev() {
            list = self.intern(cons, &[*item, list]);
        }
        list
    }

    /// `(data NAME ((p T) ...) LEVEL (ctor ((x T) ...) (i ...) WALLS) ...)`:
    /// the type `Pi p. U LEVEL` and the declaration body. Inside, `NAME`
    /// applied to the parameters is the type being defined.
    fn data(&mut self, name: &str, index: u32, items: &[Sexp]) -> Result<(u32, u32), String> {
        let params = self
            .list(nth(items, 2, "data")?, "data parameters")?
            .to_vec();
        let level = self.number(nth(items, 3, "data")?, "a universe level")?;
        let mut domains = Vec::new();
        for param in &params {
            let (bound, ty) = self.binder(param, false)?;
            let ty = ty.ok_or_else(|| "a data parameter needs a type".to_owned())?;
            let domain = self.term(ty);
            self.ord.push(bound);
            domains.push(domain);
        }
        let mut names = Vec::new();
        for ctor in &items[4..] {
            let parts = self.list(ctor, "a constructor")?;
            names.push(
                self.atom(nth(parts, 0, "constructor")?, "a constructor name")?
                    .to_owned(),
            );
        }
        self.globals.insert(name.to_owned(), index);
        self.hits.insert(name.to_owned(), names);
        let mut ctors = Vec::new();
        for ctor in &items[4..] {
            ctors.push(self.ctor(ctor));
        }
        for _ in &params {
            self.ord.pop();
        }
        self.globals.remove(name);
        let mut ty = self.intern(0, &[level]);
        for domain in domains.into_iter().rev() {
            ty = self.intern(6, &[domain?, ty]);
        }
        let ctors = ctors.into_iter().collect::<Result<Vec<_>, _>>()?;
        let list = self.term_list(&ctors, 65, 66);
        Ok((ty, self.intern(69, &[level, list])))
    }

    fn ctor(&mut self, sexp: &Sexp) -> Result<u32, String> {
        let parts = self.list(sexp, "a constructor")?.to_vec();
        let args = self
            .list(nth(&parts, 1, "constructor")?, "constructor arguments")?
            .to_vec();
        let dims = self
            .list(nth(&parts, 2, "constructor")?, "constructor dimensions")?
            .to_vec();
        let mut types = Vec::new();
        let mut pushed = 0;
        let mut outcome = Ok(());
        for arg in &args {
            match self.binder(arg, false) {
                Ok((bound, Some(ty))) => {
                    let ty = self.term(ty);
                    self.ord.push(bound);
                    pushed += 1;
                    types.push(ty);
                }
                Ok((_, None)) => outcome = Err("a constructor argument needs a type".to_owned()),
                Err(error) => outcome = Err(error),
            }
        }
        let mut bound_dims = 0;
        for dim in &dims {
            match self.atom(dim, "a dimension name") {
                Ok(name) => {
                    let name = name.to_owned();
                    self.dim.push(name);
                    bound_dims += 1;
                }
                Err(error) => outcome = Err(error),
            }
        }
        let walls = match parts.get(3) {
            Some(walls) => self.walls(walls),
            None => Ok(self.intern(35, &[])),
        };
        for _ in 0..bound_dims {
            self.dim.pop();
        }
        for _ in 0..pushed {
            self.ord.pop();
        }
        outcome?;
        let types = types.into_iter().collect::<Result<Vec<_>, _>>()?;
        let list = self.term_list(&types, 65, 66);
        Ok(self.intern(70, &[list, dims.len() as u32, walls?]))
    }

    /// `(con NAME CTOR (params ...) (args ...) (dims ...))`.
    fn con(&mut self, items: &[Sexp]) -> Result<u32, String> {
        let hit = self.atom(nth(items, 1, "con")?, "a data name")?.to_owned();
        let index = *self
            .globals
            .get(&hit)
            .ok_or_else(|| format!("unknown data {hit}"))?;
        let ctor_name = self.atom(nth(items, 2, "con")?, "a constructor name")?;
        let ctor = self
            .hits
            .get(&hit)
            .and_then(|names| names.iter().position(|name| name == ctor_name))
            .ok_or_else(|| format!("{hit} has no constructor {ctor_name}"))?;
        let mut terms = Vec::new();
        for slot in [3, 4] {
            for term in self
                .list(nth(items, slot, "con")?, "constructor terms")?
                .to_vec()
            {
                terms.push(self.term(&term)?);
            }
        }
        let mut dims = Vec::new();
        for dim in self
            .list(nth(items, 5, "con")?, "constructor dimensions")?
            .to_vec()
        {
            dims.push(self.dimension(&dim)?);
        }
        let terms = self.term_list(&terms, 65, 66);
        let dims = self.term_list(&dims, 54, 55);
        Ok(self.intern(71, &[index, ctor as u32, terms, dims]))
    }

    /// `(hit-elim (x) MOTIVE SCRUTINEE case ...)`.
    fn hit_elim(&mut self, items: &[Sexp]) -> Result<u32, String> {
        let (name, _) = self.binder(nth(items, 1, "hit-elim")?, false)?;
        self.ord.push(name);
        let motive = self.term(nth(items, 2, "hit-elim")?);
        self.ord.pop();
        let scrutinee = self.term(nth(items, 3, "hit-elim")?)?;
        let mut cases = Vec::new();
        for case in items.iter().skip(4) {
            cases.push(self.term(case)?);
        }
        let cases = self.term_list(&cases, 65, 66);
        Ok(self.intern(72, &[motive?, cases, scrutinee]))
    }

    fn walls(&mut self, sexp: &Sexp) -> Result<u32, String> {
        match sexp {
            Sexp::Atom(name) if name == "[]" => Ok(self.intern(35, &[])),
            Sexp::List(items) => {
                let head = self.atom(
                    items.first().ok_or_else(|| "empty wall".to_owned())?,
                    "wall head",
                )?;
                if head != "wall" {
                    return Err(format!("expected wall, got {head}"));
                }
                need_items(items, "wall", 4)?;
                let face = self.face(&items[1])?;
                let term = self.term(&items[2])?;
                let rest = self.walls(&items[3])?;
                Ok(self.intern(36, &[face, term, rest]))
            }
            _ => Err("expected [] or (wall ...)".to_owned()),
        }
    }
}

fn arity(tag: u8) -> usize {
    match tag {
        1 | 2 | 3 | 13 | 14 | 19 | 20 | 28 | 29 | 35 | 40 | 41 | 42 | 45 => 0,
        0 | 4 | 5 | 7 | 11 | 12 | 15 | 21 | 24 | 26 | 33 => 1,
        6 | 8 | 9 | 10 | 18 | 22 | 23 | 27 | 30 | 31 | 32 => 2,
        25 | 34 | 36 | 38 | 47 | 68 | 70 | 72 | 73 => 3,
        69 => 2,
        71 => 4,
        37 | 43 => 4,
        39 | 48 | 50 => 1,
        44 | 46 | 49 => 2,
        16 | 17 => 4,
        51 => 4,
        52 | 53 | 55 | 56 | 59 | 60 => 2,
        54 | 57 | 58 => 0,
        61 => 4,
        62 | 67 => 4,
        63 | 64 | 66 => 2,
        65 => 0,
        _ => 0,
    }
}

fn serialize(nodes: &[Node], decls: &[(String, u32, u32)]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"HYTT");
    out.extend_from_slice(&FORMAT_VERSION.to_le_bytes());
    out.extend_from_slice(&RULE_VERSION.to_le_bytes());
    out.extend_from_slice(&(nodes.len() as u32).to_le_bytes());
    out.extend_from_slice(&(decls.len() as u32).to_le_bytes());
    for node in nodes {
        out.push(node.tag);
        for field in node.fields.iter().take(arity(node.tag)) {
            out.extend_from_slice(&field.to_le_bytes());
        }
    }
    for (name, ty, body) in decls {
        out.extend_from_slice(&(name.len() as u32).to_le_bytes());
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(&ty.to_le_bytes());
        out.extend_from_slice(&body.to_le_bytes());
    }
    out
}

/// Elaborate a source text into a core package.
pub fn compile(text: &str) -> Result<Vec<u8>, String> {
    Ok(compile_with_obligations(text)?.0)
}

/// Elaborate a source text into a core package and its obligations.
pub fn compile_with_obligations(text: &str) -> Result<(Vec<u8>, Vec<Obligation>), String> {
    compile_from(Elab::new(), text)
}

/// Elaborate a source text as a package appended to a snapshot whose
/// declarations are named `prefix`, in order (for `Snapshot::append`).
pub fn compile_after(prefix: &[String], text: &str) -> Result<Vec<u8>, String> {
    let mut elab = Elab::new();
    for (index, name) in prefix.iter().enumerate() {
        elab.globals.insert(name.clone(), index as u32);
    }
    elab.base = prefix.len() as u32;
    Ok(compile_from(elab, text)?.0)
}

fn compile_from(mut elab: Elab, text: &str) -> Result<(Vec<u8>, Vec<Obligation>), String> {
    let forms = parse(text)?;
    let mut obligations = Vec::new();
    let mut decls: Vec<(String, u32, u32)> = Vec::new();
    for form in forms {
        let items = elab.list(&form, "a top-level form")?.to_vec();
        let head = elab
            .atom(
                items
                    .first()
                    .ok_or_else(|| "empty top-level form".to_owned())?,
                "a form head",
            )?
            .to_owned();
        if decl::is_class(&head) {
            obligations.extend(decl::expand(&mut elab, &items, &mut decls)?);
            continue;
        }
        if head == "data" {
            let name = elab
                .atom(nth(&items, 1, "data")?, "a data name")?
                .to_owned();
            let index = elab.base + decls.len() as u32;
            let (ty, body) = elab.data(&name, index, &items)?;
            decls.push((name.clone(), ty, body));
            elab.globals.insert(name, index);
            continue;
        }
        if head == "axiom" {
            let name = elab
                .atom(nth(&items, 1, "axiom")?, "an axiom name")?
                .to_owned();
            let ty = elab.term(
                items
                    .get(2)
                    .ok_or_else(|| format!("axiom {name} needs a type"))?,
            )?;
            let index = elab.base + decls.len() as u32;
            decls.push((name.clone(), ty, u32::MAX));
            elab.globals.insert(name, index);
            continue;
        }
        if head != "def" {
            return Err(format!("expected def, axiom or a declaration, got {head}"));
        }
        let name = elab
            .atom(nth(&items, 1, "def")?, "a definition name")?
            .to_owned();
        let ty = elab.term(
            items
                .get(2)
                .ok_or_else(|| format!("definition {name} needs a type"))?,
        )?;
        let body = elab.term(
            items
                .get(3)
                .ok_or_else(|| format!("definition {name} needs a body"))?,
        )?;
        let index = elab.base + decls.len() as u32;
        decls.push((name.clone(), ty, body));
        elab.globals.insert(name, index);
    }
    Ok((serialize(&elab.nodes, &decls), obligations))
}

/// The item at `index` of a form, or an error naming the form.
fn nth<'a>(items: &'a [Sexp], index: usize, form: &str) -> Result<&'a Sexp, String> {
    items
        .get(index)
        .ok_or_else(|| format!("{form}: missing operand {index}"))
}

/// Least item count, head included, of a fixed-arity term keyword. Forms
/// with two shapes (`transp`) give the shorter one and check the rest.
fn term_arity(head: &str) -> usize {
    match head {
        "U" | "fst" | "snd" | "suc" | "vertex" | "ext-app" | "text-app" | "unglue" => 2,
        "pi" | "sigma" | "lam" | "app" | "pair" | "ann" | "plam" | "papp" | "le" | "empty-elim"
        | "hom-lam" | "hom-app" | "ext-lam" | "text-lam" | "equiv" => 3,
        "hom" | "system" | "glue" | "hcomp" | "transp" => 4,
        "path" | "ext" | "srec-or" | "rec-or" | "text" | "glue-type" | "fill" | "comp" => 5,
        "bool-elim" | "nat-elim" | "two-elim" => 6,
        _ => 1,
    }
}

/// Least item count of a tope, dimension or face connective.
fn connective_arity(head: &str) -> usize {
    match head {
        "dnot" | "not" => 2,
        "tope-le" | "tope-and" | "tope-or" | "dand" | "dor" | "eq" | "and" | "or" => 3,
        _ => 1,
    }
}

/// A short fixed-arity form is an error, never a panic (FE.1).
fn need_items(items: &[Sexp], head: &str, need: usize) -> Result<(), String> {
    if items.len() < need {
        return Err(format!(
            "malformed ({head} ...): needs {} operands, found {}",
            need - 1,
            items.len().saturating_sub(1)
        ));
    }
    Ok(())
}
