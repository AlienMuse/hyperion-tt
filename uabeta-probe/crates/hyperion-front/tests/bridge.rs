//! E0: the bridge library (unit laws, discreteness, Segal-category skeleton,
//! C01/C02 in the shape layer).

use hyperion_front::compile;
use hyperion_kernel::{Limits, replay};

const LIBRARY: &str = include_str!("../../../examples/bridge.ht");

fn snapshot() -> hyperion_kernel::Snapshot {
    let bytes = compile(LIBRARY).expect("elaboration");
    replay(&bytes, &Limits::default()).expect("replay")
}

fn index_of(snapshot: &hyperion_kernel::Snapshot, name: &str) -> usize {
    (0..snapshot.len())
        .find(|index| snapshot.name(*index) == Some(name))
        .unwrap_or_else(|| panic!("missing {name}"))
}

#[test]
fn bridge_cold_replay() {
    let snapshot = snapshot();
    for expected in [
        "segal-id",
        "unit-left-cell",
        "segal-unit-left",
        "unit-right-cell",
        "segal-unit-right",
        "segal-category",
        "segal-category-witness",
        "is-equiv",
        "is-discrete",
        "is-rezk",
        "discrete-is-rezk",
        "reverse-arrow",
        "forward-arrow",
        "no-path-between-two",
        "two-not-discrete",
        "segal-associativity",
    ] {
        assert!(snapshot.name(index_of(&snapshot, expected)) == Some(expected));
    }
    // Everything in the bridge layer is a definition; the file uses no axioms.
    for index in 0..snapshot.len() {
        assert_eq!(
            snapshot.is_opaque(index),
            Some(false),
            "{} must not be opaque",
            snapshot.name(index).unwrap_or("?")
        );
    }
}

#[test]
fn bridge_unit_laws_apply_at_concrete_data() {
    // Instantiate both unit laws at a concrete Segal type and require the
    // kernel to check the resulting path type as written.
    let mut source = String::from(LIBRARY);
    source.push_str(
        "
(axiom A9 (U 0))
(axiom s9 (is-segal A9))
(axiom x9 A9)
(axiom y9 A9)
(axiom f9 (shom A9 x9 y9))
(def left-applied
  (path (k) (shom A9 x9 y9)
    (compose A9 x9 x9 y9 (segal-id A9 x9) f9 s9) f9)
  (segal-unit-left A9 s9 x9 y9 f9))
(def right-applied
  (path (k) (shom A9 x9 y9)
    (compose A9 x9 y9 y9 f9 (segal-id A9 y9) s9) f9)
  (segal-unit-right A9 s9 x9 y9 f9))
(def skeleton (segal-category A9 s9) (segal-category-witness A9 s9))
",
    );
    let bytes = compile(&source).expect("elaboration");
    let snapshot = replay(&bytes, &Limits::default()).expect("replay");
    for name in ["left-applied", "right-applied", "skeleton"] {
        assert!(!snapshot.is_opaque(index_of(&snapshot, name)).unwrap());
    }
}

#[test]
fn bridge_c02_is_axiom_free_and_c01_changes_shape() {
    let snapshot = snapshot();
    // C02: discreteness of `Two` is refutable without any axiom.
    let c02 = index_of(&snapshot, "two-not-discrete");
    let ty = snapshot.ty(c02).expect("type");
    assert!(ty.starts_with("(Π ") && ty.ends_with("⊥)"), "{ty}");
    // The disclosed dimension-layer axiom is deliberately *not* restated:
    // in the shape layer `shom Two 1 0` is inhabited by `reverse-arrow`.
    let names: Vec<&str> = (0..snapshot.len())
        .filter_map(|index| snapshot.name(index))
        .collect();
    assert!(!names.contains(&"hom-strict"));
    assert!(names.contains(&"reverse-arrow"));
    let arrow = index_of(&snapshot, "reverse-arrow");
    assert!(!snapshot.is_opaque(arrow).unwrap());
    // `reverse-arrow` really is a shape-layer arrow of `Two`: applying it at
    // the endpoint `0` must be definitionally `two1`.
    let mut source = String::from(LIBRARY);
    source.push_str(
        "
(def reverse-at-zero Two (text-app reverse-arrow two0))
(def reverse-is-one (path (k) Two (text-app reverse-arrow two0) two1) (plam (k) two1))
",
    );
    let bytes = compile(&source).expect("elaboration");
    let snapshot = replay(&bytes, &Limits::default()).expect("replay");
    assert_eq!(snapshot.name(snapshot.len() - 1), Some("reverse-is-one"));
}
