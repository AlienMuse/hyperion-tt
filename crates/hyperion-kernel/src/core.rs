//! Shared kernel types: failures, budgets, limits, and regimes.
//!
//! Rule identifiers used here are defined in `docs/CALCULUS.md`.

use std::fmt;

/// Failure category. Every failure carries a stable rule identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Bytes or package format are invalid.
    InvalidEncoding,
    /// A binding or index is out of scope.
    IllScoped,
    /// A type or conversion error.
    IllTyped,
    /// The rules do not decide this judgement.
    Inconclusive,
    /// A budget was exhausted.
    ResourceLimit,
    /// A kernel invariant was broken.
    InternalFault,
}

/// A kernel failure with a stable rule identifier.
#[derive(Debug, Clone)]
pub struct Failure {
    kind: Kind,
    rule: &'static str,
    message: String,
}

impl Failure {
    pub(crate) fn new(kind: Kind, rule: &'static str, message: impl Into<String>) -> Self {
        Self {
            kind,
            rule,
            message: message.into(),
        }
    }

    /// The failure category.
    pub fn kind(&self) -> Kind {
        self.kind
    }

    /// The stable rule identifier, for example `TY.6`.
    pub fn rule(&self) -> &'static str {
        self.rule
    }

    /// A short, non-normative description.
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} [{}]: {}",
            self.rule,
            kind_name(self.kind),
            self.message
        )
    }
}

impl std::error::Error for Failure {}

fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::InvalidEncoding => "invalid encoding",
        Kind::IllScoped => "ill-scoped",
        Kind::IllTyped => "ill-typed",
        Kind::Inconclusive => "inconclusive",
        Kind::ResourceLimit => "resource limit",
        Kind::InternalFault => "internal fault",
    }
}

/// Resource limits for one replay call.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// Maximum package size in bytes.
    pub bytes: usize,
    /// Maximum number of nodes.
    pub nodes: usize,
    /// Maximum number of declarations.
    pub declarations: usize,
    /// Maximum evaluation and checking steps.
    pub steps: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            bytes: 8 << 20,
            nodes: 100_000,
            declarations: 16_384,
            steps: 8_000_000,
        }
    }
}

/// Maximum recursion depth for evaluator and checker.
pub(crate) const MAX_DEPTH: u32 = 256;

/// Entries kept by each evaluation memo before it is emptied (RS.8). A memo
/// is a cache of pure functions, so emptying it changes cost, never results;
/// the cap bounds the memory a single declaration can pin.
pub(crate) const MEMO_CAPACITY: usize = 1 << 18;

/// Hasher of the evaluation memos (RS.8). Their keys are addresses and small
/// integers chosen by the kernel itself, never by a package, so a fast
/// multiplicative hash suffices; it changes cost, never results.
#[derive(Default)]
pub(crate) struct MemoHasher(u64);

impl std::hash::Hasher for MemoHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.write_u64(u64::from(*byte));
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

/// Steps the full normal form of one declaration may take (RS.9). It is
/// charged to the replay budget like every other step.
pub(crate) const NORMAL_STEPS: u64 = 100_000;

/// A step budget shared by one replay call.
pub(crate) struct Budget {
    steps: u64,
    /// Steps that must stay unspent; a spend reaching into them fails with
    /// RS.9. Zero except while a normal form is read back.
    floor: u64,
}

impl Budget {
    pub(crate) fn new(limits: &Limits) -> Self {
        Self {
            steps: limits.steps,
            floor: 0,
        }
    }

    pub(crate) fn left(&self) -> u64 {
        self.steps
    }

    pub(crate) fn spend(&mut self, n: u64) -> Result<(), Failure> {
        if self.steps < n {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "RS.1",
                "step budget exhausted",
            ));
        }
        if self.steps - n < self.floor {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "RS.9",
                "normal-form read-back budget exhausted",
            ));
        }
        self.steps -= n;
        Ok(())
    }

    pub(crate) fn set_floor(&mut self, floor: u64) {
        self.floor = floor;
    }
}

pub(crate) fn check_depth(depth: u32) -> Result<(), Failure> {
    if depth > MAX_DEPTH {
        Err(Failure::new(
            Kind::ResourceLimit,
            "RS.5",
            "recursion depth exceeded",
        ))
    } else {
        Ok(())
    }
}
