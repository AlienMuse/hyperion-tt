//! H1-1: deterministic parallel checking.

use hyperion_driver::{Cache, check_parallel, check_parallel_with, check_reference, program};
use hyperion_kernel::Limits;

fn source() -> String {
    let mut text = String::from(
        "(def id (pi (A (U 0)) (pi (x A) A)) (lam (A) (lam (x) x)))\n\
         (def n0 Nat (app (app id Nat) zero))\n\
         (def p0 (path (i) Bool true true) (plam (i) true))\n\
         (def c0 Bool (comp (i) Bool false (wall (eq i 1) true [])))\n",
    );
    // A shared chain, an independent block, and one deliberate rejection.
    for index in 1..12 {
        text.push_str(&format!(
            "(def n{index} Nat (app (app id Nat) n{}))\n",
            index - 1
        ));
    }
    for index in 1..8 {
        text.push_str(&format!(
            "(def p{index} (path (i) Bool true true) (plam (i) true))\n"
        ));
    }
    for index in 1..6 {
        text.push_str(&format!("(def b{index} Bool (app (app id Bool) true))\n"));
    }
    text.push_str("(def bad Bool zero)\n");
    for index in 1..4 {
        text.push_str(&format!("(def q{index} Bool (app (app id Bool) false))\n"));
    }
    text
}

fn digest(view: &[hyperion_driver::DeclVerdict]) -> Vec<(usize, String, String)> {
    view.iter()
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
fn h1_parallel_matches_the_reference_at_1_2_4_8_threads() {
    let program = program(&source());
    let limits = Limits::default();
    let reference = digest(&check_reference(&program, &limits));
    for threads in [1usize, 2, 4, 8] {
        let parallel = digest(&check_parallel(&program, &limits, threads));
        assert_eq!(parallel, reference, "threads = {threads}");
    }
}

#[test]
fn h1_parallel_with_a_warm_cache_matches_the_reference() {
    let program = program(&source());
    let limits = Limits::default();
    let reference = digest(&check_reference(&program, &limits));
    let mut cache = Cache::new();
    let cold = digest(&check_parallel_with(&program, &limits, 4, &mut cache));
    assert_eq!(cold, reference);
    let hits_after_cold = cache.hits;
    let warm = digest(&check_parallel_with(&program, &limits, 4, &mut cache));
    assert_eq!(warm, reference);
    assert!(
        cache.hits > hits_after_cold,
        "the warm run must reuse the entries"
    );
}

#[test]
fn h1_a_rejection_is_attributed_to_the_rejected_declaration() {
    let program = program(&source());
    let limits = Limits::default();
    let reference = check_reference(&program, &limits);
    let rejected: Vec<usize> = reference
        .iter()
        .filter(|verdict| !verdict.verdict.is_accepted())
        .map(|verdict| verdict.index)
        .collect();
    assert!(!rejected.is_empty(), "the fixture must contain a rejection");
    let parallel = check_parallel(&program, &limits, 4);
    let parallel_rejected: Vec<usize> = parallel
        .iter()
        .filter(|verdict| !verdict.verdict.is_accepted())
        .map(|verdict| verdict.index)
        .collect();
    assert_eq!(parallel_rejected, rejected);
}
