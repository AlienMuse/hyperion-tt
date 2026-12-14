//! Content-addressed incremental cache (H1-2).
//!
//! A declaration's digest is a hash of
//!
//! * the declaration text (name, type and body roots),
//! * the digests of its dependency closure,
//! * the kernel's rule version,
//! * the limits in force.
//!
//! Two digests are equal only when every component is equal. A change in the
//! rules or in the limits therefore invalidates every entry.

use std::collections::HashMap;

use hyperion_kernel::{Limits, RULE_VERSION};

use crate::{DeclVerdict, Program};

/// A digest of the limits in force.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LimitsDigest(pub u64);

impl LimitsDigest {
    pub fn of(limits: &Limits) -> Self {
        let mut hash = FNV_OFFSET;
        for value in [
            limits.bytes as u64,
            limits.nodes as u64,
            limits.declarations as u64,
            limits.steps,
        ] {
            hash = fnv(hash, value.to_le_bytes());
        }
        LimitsDigest(hash)
    }
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn fnv(mut hash: u64, bytes: impl AsRef<[u8]>) -> u64 {
    for &byte in bytes.as_ref() {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

pub fn hash_text(text: &str) -> u64 {
    fnv(FNV_OFFSET, text.as_bytes())
}

/// Digest of one declaration: text, dependency closure, rules, limits.
pub fn digest_of(
    program: &Program,
    index: usize,
    limits_digest: LimitsDigest,
    digests: &mut Vec<Option<u64>>,
) -> u64 {
    if let Some(digest) = digests[index] {
        return digest;
    }
    let mut hash = FNV_OFFSET;
    hash = fnv(hash, program.forms[index].text.as_bytes());
    for &dep in &program.deps[index] {
        let dep_digest = digest_of(program, dep, limits_digest, digests);
        hash = fnv(hash, dep_digest.to_le_bytes());
    }
    hash = fnv(hash, RULE_VERSION.to_le_bytes());
    hash = fnv(hash, limits_digest.0.to_le_bytes());
    digests[index] = Some(hash);
    hash
}

/// Digest a whole program in declaration order.
pub fn digests(program: &Program, limits_digest: LimitsDigest) -> Vec<u64> {
    let mut out = vec![None; program.forms.len()];
    for index in 0..program.forms.len() {
        digest_of(program, index, limits_digest, &mut out);
    }
    out.into_iter().map(|digest| digest.unwrap_or(0)).collect()
}

/// A digest-addressed store of verdicts.
#[derive(Clone, Debug, Default)]
pub struct Cache {
    entries: HashMap<u64, DeclVerdict>,
    pub hits: usize,
    pub misses: usize,
}

impl Cache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&mut self, digest: u64) -> Option<DeclVerdict> {
        match self.entries.get(&digest) {
            Some(verdict) => {
                self.hits += 1;
                let mut verdict = verdict.clone();
                verdict.index = usize::MAX;
                Some(verdict)
            }
            None => {
                self.misses += 1;
                None
            }
        }
    }

    pub fn insert(&mut self, digest: u64, verdict: DeclVerdict) {
        self.entries.insert(digest, verdict);
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}
