//! Package decoding and cold replay.

use std::rc::Rc;

use crate::arena::{Arena, Node, Tag, TermId};
use crate::check::Checker;
use crate::core::{Budget, Failure, Kind, Limits, NORMAL_STEPS};
use crate::print::pretty;
use crate::value::{Evaluator, Levels, Val};

pub const FORMAT_VERSION: u16 = 1;
pub const RULE_VERSION: u16 = 13;

#[derive(Clone)]
pub(crate) struct Global {
    pub(crate) ty: Rc<Val>,
    pub(crate) value: Option<Rc<Val>>,
    /// The specification of a higher inductive type (HIT.1).
    pub(crate) hit: Option<Rc<crate::hit::HitSpec>>,
}

/// A checked declaration.
#[derive(Clone)]
pub struct CheckedDecl {
    name: String,
    ty: TermId,
    body: TermId,
    normal: TermId,
    opaque: bool,
}

impl CheckedDecl {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn normal(&self) -> TermId {
        self.normal
    }

    pub fn ty(&self) -> TermId {
        self.ty
    }

    pub fn body(&self) -> TermId {
        self.body
    }

    pub fn is_opaque(&self) -> bool {
        self.opaque
    }
}

/// An immutable snapshot of checked declarations.
#[derive(Clone)]
pub struct Snapshot {
    pub(crate) arena: Arena,
    pub(crate) globals: Vec<Global>,
    decls: Vec<CheckedDecl>,
}

impl std::fmt::Debug for Snapshot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Snapshot")
            .field("declarations", &self.decls.len())
            .finish()
    }
}

impl Snapshot {
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    /// Number of interned term nodes.
    pub fn nodes(&self) -> usize {
        self.arena.len()
    }

    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    pub fn declarations(&self) -> &[CheckedDecl] {
        &self.decls
    }

    pub fn name(&self, index: usize) -> Option<&str> {
        self.decls.get(index).map(CheckedDecl::name)
    }

    pub fn normal(&self, index: usize) -> Option<String> {
        self.decls
            .get(index)
            .map(|decl| pretty(&self.arena, decl.normal))
    }

    pub fn ty(&self, index: usize) -> Option<String> {
        self.decls
            .get(index)
            .map(|decl| pretty(&self.arena, decl.ty))
    }

    pub fn is_opaque(&self, index: usize) -> Option<bool> {
        self.decls.get(index).map(CheckedDecl::is_opaque)
    }

    pub fn body(&self, index: usize) -> Option<String> {
        self.decls
            .get(index)
            .map(|decl| pretty(&self.arena, decl.body))
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8], Failure> {
        let end = self
            .pos
            .checked_add(count)
            .filter(|end| *end <= self.bytes.len())
            .ok_or_else(|| Failure::new(Kind::InvalidEncoding, "FMT.10", "truncated package"))?;
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, Failure> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, Failure> {
        let bytes = self.take(2)?;
        Ok(u16::from_le_bytes([bytes[0], bytes[1]]))
    }

    fn u32(&mut self) -> Result<u32, Failure> {
        let bytes = self.take(4)?;
        Ok(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    }

    fn finished(&self) -> bool {
        self.pos == self.bytes.len()
    }
}

struct RawDecl {
    name: String,
    ty: u32,
    body: u32,
    opaque: bool,
}

fn decode_into(
    arena: &mut Arena,
    bytes: &[u8],
    limits: &Limits,
    existing_decls: usize,
) -> Result<(Vec<TermId>, Vec<RawDecl>), Failure> {
    if bytes.len() > limits.bytes {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "RS.4",
            "package exceeds byte limit",
        ));
    }
    let mut reader = Reader::new(bytes);

    let magic = reader.take(4)?;
    if magic != b"HYTT" {
        return Err(Failure::new(Kind::InvalidEncoding, "FMT.1", "bad magic"));
    }
    let format = reader.u16()?;
    if format != FORMAT_VERSION {
        return Err(Failure::new(
            Kind::InvalidEncoding,
            "FMT.2",
            "unsupported format version",
        ));
    }
    let rules = reader.u16()?;
    if rules == 0 || rules > RULE_VERSION {
        return Err(Failure::new(
            Kind::InvalidEncoding,
            "FMT.2",
            "unsupported rule version",
        ));
    }
    let node_count = reader.u32()? as usize;
    let decl_count = reader.u32()? as usize;
    if arena.len() + node_count > limits.nodes {
        return Err(Failure::new(Kind::ResourceLimit, "RS.2", "too many nodes"));
    }
    if existing_decls + decl_count > limits.declarations {
        return Err(Failure::new(
            Kind::ResourceLimit,
            "RS.3",
            "too many declarations",
        ));
    }

    let mut map: Vec<TermId> = Vec::with_capacity(node_count);
    for index in 0..node_count {
        let tag_byte = reader.u8()?;
        let tag = Tag::from_u8(tag_byte)
            .ok_or_else(|| Failure::new(Kind::InvalidEncoding, "FMT.4", "unknown tag"))?;
        if (tag as u8) >= 51 && rules < 6 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 6",
            ));
        }
        if tag == Tag::HParam {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "internal tag in a package",
            ));
        }
        if (tag as u8) >= 69 && rules < 12 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 12",
            ));
        }
        if (tag as u8) >= 67 && rules < 9 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 9",
            ));
        }
        if (tag as u8) >= 62 && rules < 8 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 8",
            ));
        }
        if (tag as u8) >= 61 && rules < 7 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 7",
            ));
        }
        if (tag as u8) >= 40 && rules < 5 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 5",
            ));
        }
        if (tag as u8) >= 37 && rules < 4 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 4",
            ));
        }
        if (tag as u8) >= 28 && rules < 3 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 3",
            ));
        }
        if (tag as u8) >= 19 && rules < 2 {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.4",
                "tag requires rule version 2",
            ));
        }
        let arity = tag.arity();
        let mut fields = [0u32; 4];
        for field in fields.iter_mut().take(arity) {
            *field = reader.u32()?;
        }
        for (slot, field) in fields.iter().enumerate().take(arity) {
            if tag.is_child(slot) && *field as usize >= index {
                return Err(Failure::new(
                    Kind::InvalidEncoding,
                    "FMT.5",
                    "child index is not strictly earlier",
                ));
            }
        }
        let mut mapped = [0u32; 4];
        for (slot, field) in fields.iter().enumerate().take(arity) {
            mapped[slot] = if tag.is_child(slot) {
                map[*field as usize]
            } else {
                *field
            };
        }
        let id = arena.intern(Node {
            tag,
            a: mapped[0],
            b: mapped[1],
            c: mapped[2],
            d: mapped[3],
        });
        map.push(id);
    }

    let mut raw_decls = Vec::with_capacity(decl_count);
    for _ in 0..decl_count {
        let length = reader.u32()? as usize;
        let name_bytes = reader.take(length)?;
        let name = std::str::from_utf8(name_bytes)
            .map_err(|_| Failure::new(Kind::InvalidEncoding, "FMT.6", "invalid utf-8 name"))?
            .to_owned();
        let ty = reader.u32()?;
        let body = reader.u32()?;
        let opaque = body == u32::MAX;
        if ty as usize >= node_count || (!opaque && body as usize >= node_count) {
            return Err(Failure::new(
                Kind::InvalidEncoding,
                "FMT.8",
                "declaration root out of range",
            ));
        }
        raw_decls.push(RawDecl {
            name,
            ty,
            body,
            opaque,
        });
    }
    if !reader.finished() {
        return Err(Failure::new(
            Kind::InvalidEncoding,
            "FMT.7",
            "trailing bytes",
        ));
    }
    Ok((map, raw_decls))
}

/// RS.9: the normal form recorded for a declaration.
///
/// The full normal form unfolds every earlier declaration. A proof that runs
/// through Glue compositions can have one that is small as a shared graph yet
/// astronomically large as a tree, and the normal form is a record of the
/// declaration, not part of its judgement. So the full read-back gets a budget
/// of its own, `NORMAL_STEPS`, charged to the replay budget. Past it, or past
/// the depth limit, the body is read back with the earlier declarations
/// folded: each stays an atom, as an opaque declaration does, and only the
/// body's own redexes reduce. Should the folded read-back fail as well, the
/// unbounded full read-back of earlier rule sets runs, so no package that rule
/// set 12 accepted is rejected now.
fn normal_form(ev: &mut Evaluator, body: TermId, value: &Rc<Val>) -> Result<TermId, Failure> {
    let top = Levels::new(0, 0);
    ev.budget
        .set_floor(ev.budget.left().saturating_sub(NORMAL_STEPS));
    let full = ev.quote(top, value, 0);
    ev.budget.set_floor(0);
    match full {
        Err(failure) if matches!(failure.rule(), "RS.9" | "RS.5") => {
            ev.fold_globals = true;
            let folded = ev.eval(body, &None, 0).and_then(|v| ev.quote(top, &v, 0));
            ev.fold_globals = false;
            folded.or_else(|_| ev.quote(top, value, 0))
        }
        other => other,
    }
}

impl Snapshot {
    /// An empty snapshot.
    pub fn empty() -> Self {
        Self {
            arena: Arena::new(),
            globals: Vec::new(),
            decls: Vec::new(),
        }
    }

    /// Append a package to a copy of this snapshot.
    ///
    /// The receiver is not modified: on failure the caller keeps its prefix.
    pub fn append(&self, bytes: &[u8], limits: &Limits) -> Result<Snapshot, Failure> {
        let mut snapshot = self.clone();
        let (map, raw_decls) =
            decode_into(&mut snapshot.arena, bytes, limits, snapshot.decls.len())?;
        let mut budget = Budget::new(limits);
        for raw in raw_decls {
            let ty = map[raw.ty as usize];
            let body = if raw.opaque {
                ty
            } else {
                map[raw.body as usize]
            };
            let mut hit = None;
            let (type_value, value, normal) = {
                let Snapshot { arena, globals, .. } = &mut snapshot;
                let index = globals.len() as u32;
                let mut evaluator = Evaluator::new(arena, &globals[..], &mut budget);
                if !raw.opaque && evaluator.arena.node(body).tag == Tag::Data {
                    let mut checker = Checker::new(&mut evaluator);
                    let (type_value, spec) = crate::hit::check_data(&mut checker, index, ty, body)
                        .map_err(|failure| named(failure, &raw.name))?;
                    hit = Some(spec);
                    (type_value, Some(crate::hit::former(index)), body)
                } else if raw.opaque {
                    let type_value = {
                        let mut checker = Checker::new(&mut evaluator);
                        checker
                            .check_opaque(ty)
                            .map_err(|failure| named(failure, &raw.name))?
                    };
                    (type_value, None, ty)
                } else {
                    let (type_value, value) = {
                        let mut checker = Checker::new(&mut evaluator);
                        checker
                            .check_decl(ty, body)
                            .map_err(|failure| named(failure, &raw.name))?
                    };
                    let normal = normal_form(&mut evaluator, body, &value)?;
                    (type_value, Some(value), normal)
                }
            };
            snapshot.globals.push(Global {
                ty: type_value,
                value,
                hit,
            });
            snapshot.decls.push(CheckedDecl {
                name: raw.name,
                ty,
                body,
                normal,
                opaque: raw.opaque,
            });
        }
        Ok(snapshot)
    }
}

fn named(failure: Failure, name: &str) -> Failure {
    Failure::new(
        failure.kind(),
        failure.rule(),
        format!("{name}: {}", failure.message()),
    )
}

/// Decode and check a package from empty context.
pub fn replay(bytes: &[u8], limits: &Limits) -> Result<Snapshot, Failure> {
    Snapshot::empty().append(bytes, limits)
}
