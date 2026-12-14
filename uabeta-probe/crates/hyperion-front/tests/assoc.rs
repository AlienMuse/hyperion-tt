//! The shape-type directed library and Riehl-Shulman's associativity theorem.

use hyperion_front::compile;
use hyperion_kernel::{Limits, replay};

const LIBRARY: &str = include_str!("../../../examples/text-directed.ht");

fn snapshot() -> hyperion_kernel::Snapshot {
    let bytes = compile(LIBRARY).expect("elaboration");
    replay(&bytes, &Limits::default()).expect("replay")
}

#[test]
fn the_library_replays_and_contains_the_associativity_theorem() {
    let snapshot = snapshot();
    let names: Vec<&str> = (0..snapshot.len())
        .filter_map(|index| snapshot.name(index))
        .collect();
    for expected in [
        "shom",
        "shom2",
        "is-segal",
        "compose",
        "comp-unique",
        "is-segal-B",
        "square-fg",
        "square-gh",
        "ell",
        "phi1",
        "phi2",
        "segal-associativity",
    ] {
        assert!(names.contains(&expected), "missing {expected}");
    }
    // The theorem is a definition, not an axiom.
    let theorem = (0..snapshot.len())
        .find(|index| snapshot.name(*index) == Some("segal-associativity"))
        .expect("theorem");
    assert_eq!(snapshot.is_opaque(theorem), Some(false));
}

#[test]
fn the_theorem_applies_at_concrete_data_with_the_claimed_type() {
    // Instantiating the theorem at a concrete Segal type must produce the path
    // between the two composites; the kernel checks the type as written.
    let mut source = String::from(LIBRARY);
    source.push_str(
        "
(axiom A9 (U 0))
(axiom s9 (is-segal A9))
(axiom w9 A9)
(axiom x9 A9)
(axiom y9 A9)
(axiom z9 A9)
(axiom f9 (shom A9 w9 x9))
(axiom g9 (shom A9 x9 y9))
(axiom h9 (shom A9 y9 z9))
(def associativity-applied
  (path (k) (shom A9 w9 z9)
    (compose A9 w9 y9 z9 (compose A9 w9 x9 y9 f9 g9 s9) h9 s9)
    (compose A9 w9 x9 z9 f9 (compose A9 x9 y9 z9 g9 h9 s9) s9))
  (segal-associativity A9 s9 w9 x9 y9 z9 f9 g9 h9))
",
    );
    let bytes = compile(&source).expect("elaboration");
    let snapshot = replay(&bytes, &Limits::default()).expect("replay");
    let index = (0..snapshot.len())
        .find(|index| snapshot.name(*index) == Some("associativity-applied"))
        .expect("applied theorem");
    assert!(!snapshot.normal(index).expect("normal").is_empty());
}

#[test]
fn composition_of_paths_in_a_shape_type_is_available() {
    // `concat` composes paths in an ambient type; here the ambient type is a
    // shape type, so the composition is pointwise in the shape variables.
    let mut source = String::from(LIBRARY);
    source.push_str(
        "
(axiom A8 (U 0))
(axiom x8 A8)
(axiom y8 A8)
(axiom p8 (shom A8 x8 y8))
(axiom loop8 (path (k) (shom A8 x8 y8) p8 p8))
(def glued8 (path (k) (shom A8 x8 y8) p8 p8)
  (concat (shom A8 x8 y8) p8 p8 p8 loop8 loop8))
",
    );
    let bytes = compile(&source).expect("elaboration");
    replay(&bytes, &Limits::default()).expect("replay");
}
