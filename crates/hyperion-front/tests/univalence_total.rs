//! `pathToEquiv (ua e) = e` as a whole path, and multi-wall universe
//! composition (GL.3). Both samples are replayed from a cold snapshot; the
//! boundary equations are exercised by the samples' own types.

use hyperion_front::compile;
use hyperion_kernel::{Limits, replay};

fn accepted(source: &str) -> usize {
    let bytes = compile(source).expect("elaboration");
    replay(&bytes, &Limits::default()).expect("replay").len()
}

const UNIVALENCE: &str = include_str!("../../../examples/univalence.ht");
const COMPOSITION: &str = include_str!("../../../examples/universe-composition.ht");
const PROPEXT: &str = include_str!("../../../examples/propext.ht");

#[test]
fn propext_is_a_theorem() {
    // prop-is-set, prop-equiv, propext, hProp, is-prop-is-prop, hprop-ext on
    // top of the 22 univalence declarations; no axiom.
    assert_eq!(accepted(PROPEXT), 28);
    assert!(!PROPEXT.contains("(axiom"));
}

#[test]
fn univalence_round_trip_replays() {
    assert_eq!(accepted(UNIVALENCE), 22);
}

#[test]
fn multi_wall_composition_replays() {
    assert_eq!(accepted(COMPOSITION), 5);
}

#[test]
fn ua_beta_holds_definitionally() {
    // `transport (ua e) x` reduces to `e.fwd x`, so the round-trip proof can
    // be the reflexivity path there; the sample relies on exactly this.
    let source = format!(
        "{UNIVALENCE}
         (def rr (pi (A (U 0)) (pi (B (U 0)) (pi (e (Equiv A B)) (pi (x A)
           (path (k) B (transport A B (ua A B e) x) (app (fst e) x))))))
           (lam (A) (lam (B) (lam (e) (lam (x) (plam (k) (app (fst e) x)))))))"
    );
    assert_eq!(accepted(&source), 23);
}

#[test]
fn a_second_wall_type_is_rejected_when_it_disagrees() {
    // The two walls of the sample's system have different endpoints; asking
    // the composite for a pair of endpoints it does not have fails.
    let source = r#"
(def bad
  (pi (A (U 0)) (pi (P (path (i) (U 0) A Bool)) (pi (Q (path (i) (U 0) A Nat))
    (path (j) (U 0) Nat Bool))))
  (lam (A) (lam (P) (lam (Q) (plam (j)
    (comp (i) (U 0) A
      (wall (eq j 0) (papp P i)
      (wall (eq j 1) (papp Q i) []))))))))"#;
    assert!(
        compile(source).is_err() || {
            let bytes = compile(source).expect("elaboration");
            replay(&bytes, &Limits::default()).is_err()
        }
    );
}
