//! The tactic engine end to end: every expansion is replayed by the kernel
//! from an empty snapshot, so a passing test means the kernel accepted the
//! generated term, not that the engine believes it.

use hyperion_kernel::{Limits, replay};
use hyperion_tactic::{Expansion, expand};

fn prove(source: &str) -> Expansion {
    let expansion = expand(source, &Limits::default()).expect("tactics succeed");
    let bytes = hyperion_front::compile(&expansion.source).expect("expanded source elaborates");
    replay(&bytes, &Limits::default()).expect("kernel accepts the expansion from cold");
    expansion
}

fn fails(source: &str) -> String {
    expand(source, &Limits::default()).expect_err("tactics fail")
}

const POINTS: &str = "
(axiom A (U 0))
(axiom a A) (axiom b A) (axiom c A) (axiom d A)";

#[test]
fn intros_and_assumption_prove_the_identity() {
    let expansion = prove("(theorem id (pi (A (U 0)) (pi (x A) A)) (by intros assumption))");
    assert_eq!(expansion.proved[0].term, "(lam (A) (lam (x) x))");
}

#[test]
fn intro_unfolds_definitions() {
    // `endo Bool` unfolds to `Π (x : Bool). Bool` before `intro` applies.
    let expansion = prove(
        "(def endo (pi (A (U 0)) (U 0)) (lam (A) (pi (x A) A)))
         (theorem e (endo Bool) (by (intro b) assumption))",
    );
    assert_eq!(expansion.proved[0].term, "(lam (b) b)");
}

#[test]
fn kan_reverses_a_path() {
    let expansion = prove(
        "(theorem sym (pi (A (U 0)) (pi (x A) (pi (y A) (pi (p (path (k) A x y)) (path (k) A y x)))))
           (by intros kan))",
    );
    assert!(
        expansion.proved[0].term.contains("dnot"),
        "{}",
        expansion.proved[0].term
    );
}

#[test]
fn kan_composes_a_chain_of_three() {
    let source = format!(
        "{POINTS}
         (axiom p (path (k) A a b)) (axiom q (path (k) A c b)) (axiom r (path (k) A c d))
         (theorem chain (pi (u (path (k) A a b)) (pi (v (path (k) A c b)) (pi (w (path (k) A c d))
             (path (k) A a d))))
           (by intros kan))"
    );
    let expansion = prove(&source);
    // a → b, b → c (reversed v), c → d: two composites.
    assert_eq!(expansion.proved[0].term.matches("(comp ").count(), 2);
}

#[test]
fn kan_fills_a_connection_square() {
    // `λ j i. p (i ∧ j)` has left side `refl x`, right side `p`.
    let expansion = prove(
        "(theorem conn (pi (A (U 0)) (pi (x A) (pi (y A) (pi (p (path (k) A x y))
             (path (j) (path (i) A x (papp p j)) (plam (i) x) p)))))
           (by intros kan))",
    );
    assert!(
        expansion.proved[0].term.contains("dand"),
        "{}",
        expansion.proved[0].term
    );
}

#[test]
fn kan_uses_definitional_equality() {
    // Transport in Bool is the identity, so the endpoints are equal only
    // definitionally; the degenerate filler is found by the kernel.
    prove(
        "(theorem t (pi (x Bool) (path (k) Bool (comp (i) Bool x []) x))
           (by intros kan))",
    );
}

#[test]
fn kan_reports_an_unreachable_endpoint() {
    let source = format!(
        "{POINTS}
         (theorem nope (pi (u (path (k) A a b)) (path (k) A a c)) (by intros kan))"
    );
    let failure = fails(&source);
    assert!(failure.contains("kan: no filler"), "{failure}");
}

#[test]
fn split_and_apply_build_pairs_and_applications() {
    let source = format!(
        "{POINTS}
         (axiom f (pi (x A) A))
         (theorem pr (sigma (x A) (path (k) A (f x) (f x)))
           (by split (apply f) (exact a) refl))"
    );
    let expansion = prove(&source);
    let term = &expansion.proved[0].term;
    assert!(term.starts_with("(pair (f a) (plam ("), "{term}");
    assert!(term.ends_with(") (f (f a))))"), "{term}");
}

#[test]
fn a_wrong_exact_is_rejected_by_the_kernel() {
    let failure = fails("(theorem bad Bool (by (exact zero)))");
    assert!(failure.contains("kernel rejected"), "{failure}");
}

#[test]
fn unsolved_goals_are_reported() {
    let failure = fails("(theorem open (pi (b Bool) Bool) (by intro))");
    assert!(failure.contains("goal(s) left"), "{failure}");
    assert!(failure.contains("⊢ Bool"), "{failure}");
}

#[test]
fn auto_combines_intro_and_kan() {
    prove(
        "(theorem trans (pi (A (U 0)) (pi (x A) (pi (y A) (pi (z A)
             (pi (p (path (k) A x y)) (pi (q (path (k) A y z)) (path (k) A x z)))))))
           (by auto))",
    );
}

#[test]
fn segal_composes_arrows_with_the_library_compose() {
    let library = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/text-directed.ht"
    ))
    .expect("library");
    let source = format!(
        "{library}
         (theorem three (pi (A (U 0)) (pi (s (is-segal A)) (pi (w A) (pi (x A) (pi (y A) (pi (z A)
             (pi (f (shom A w x)) (pi (g (shom A x y)) (pi (h (shom A y z)) (shom A w z))))))))))
           (by intros segal))"
    );
    let expansion = prove(&source);
    let term = &expansion.proved[0].term;
    assert_eq!(term.matches("(compose ").count(), 2, "{term}");
}

#[test]
fn kan_searches_the_whole_free_de_morgan_square() {
    // `λ j i. p (i ∨ (j ∧ ¬j))`: its left side is `p (j ∧ ¬j)`, which no
    // connection, reversal or constant produces; the 168-element search does.
    let expansion = prove(
        "(theorem wide (pi (A (U 0)) (pi (x A) (pi (y A) (pi (p (path (k) A x y))
             (path (j) (path (i) A (papp p (dand j (dnot j))) y) p p)))))
           (by intros kan))",
    );
    let term = &expansion.proved[0].term;
    assert!(term.contains("dor") && term.contains("dnot"), "{term}");
}

#[test]
fn corner_filter_keeps_the_kernel_probes_few() {
    // Corners x, x, x, y: only elements with truth table 1000 survive the
    // accelerated filter, so `i ∧ j` is reached in 3 probes (v1.0.0: 6)
    // instead of walking the candidate list.
    let expansion = prove(
        "(theorem conn (pi (A (U 0)) (pi (x A) (pi (y A) (pi (p (path (k) A x y))
             (path (j) (path (i) A x (papp p j)) (plam (i) x) p)))))
           (by intros kan))",
    );
    assert!(
        expansion.proved[0].probes <= 3,
        "{} probes",
        expansion.proved[0].probes
    );
}
