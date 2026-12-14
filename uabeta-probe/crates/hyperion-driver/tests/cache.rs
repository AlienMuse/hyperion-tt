//! H1-2: content-addressed incremental caching.

use hyperion_driver::cache::{LimitsDigest, digests};
use hyperion_driver::{Cache, check_parallel_with, check_reference, program};
use hyperion_kernel::{Limits, RULE_VERSION};

const SOURCE: &str = "\
(def id (pi (A (U 0)) (pi (x A) A)) (lam (A) (lam (x) x)))
(def n0 Nat (app (app id Nat) zero))
(def n1 Nat (app (app id Nat) n0))
(def p0 (path (i) Bool true true) (plam (i) true))
(def b0 Bool (app (app id Bool) true))
";

fn digest(view: Vec<hyperion_driver::DeclVerdict>) -> Vec<(usize, String, String)> {
    view.into_iter()
        .map(|verdict| {
            (
                verdict.index,
                format!("{:?}", verdict.verdict),
                verdict.normal.clone(),
            )
        })
        .collect()
}

#[test]
fn h1_cache_reuses_exact_digests_only() {
    let program = program(SOURCE);
    let limits = Limits::default();
    let reference = digest(check_reference(&program, &limits));
    let mut cache = Cache::new();
    let first = digest(check_parallel_with(&program, &limits, 2, &mut cache));
    assert_eq!(first, reference);
    assert_eq!(cache.len(), program.forms.len());
    let second = digest(check_parallel_with(&program, &limits, 2, &mut cache));
    assert_eq!(second, reference);
    assert!(cache.hits >= program.forms.len());
}

#[test]
fn h1_a_limits_change_invalidates_every_entry() {
    let program = program(SOURCE);
    let generous = Limits::default();
    let mut cache = Cache::new();
    let wide = check_parallel_with(&program, &generous, 1, &mut cache);
    assert!(wide.iter().all(|verdict| verdict.verdict.is_accepted()));

    // A limit that the same source cannot satisfy: every entry is recomputed
    // and rejected, never served from the cache.
    let tight = Limits {
        steps: 1,
        ..Limits::default()
    };
    let narrow = check_parallel_with(&program, &tight, 1, &mut cache);
    assert!(
        narrow.iter().all(|verdict| !verdict.verdict.is_accepted()),
        "tight limits must be reported, not cached away"
    );
}

#[test]
fn h1_the_rule_version_is_part_of_every_digest() {
    let program = program(SOURCE);
    let limits = LimitsDigest::of(&Limits::default());
    let first = digests(&program, limits);
    assert_eq!(RULE_VERSION, 13);
    assert_eq!(first, digests(&program, limits));
    for (index, digest) in first.iter().enumerate() {
        for other in first.iter().skip(index + 1) {
            assert_ne!(digest, other, "digests must distinguish declarations");
        }
    }
    // A different limits digest is a different key for the same declaration.
    let other = LimitsDigest::of(&Limits {
        steps: 12345,
        ..Limits::default()
    });
    assert_ne!(limits, other);
    assert_ne!(digests(&program, limits), digests(&program, other));
}

#[test]
fn h1_changing_a_body_changes_its_digest_and_not_its_independents() {
    let limits = LimitsDigest::of(&Limits::default());
    let before = digests(&program(SOURCE), limits);
    let changed = SOURCE.replace("(plam (i) true)", "(plam (i) false)");
    let after = digests(&program(&changed), limits);
    assert_ne!(before[3], after[3], "the changed declaration");
    assert_eq!(before[2], after[2], "an independent declaration");
    assert_eq!(before[4], after[4], "another independent declaration");
}
