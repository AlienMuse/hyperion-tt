//! D1-1: declaration expansion, obligations and cold replay of the samples.

use hyperion_front::compile_with_obligations;
use hyperion_kernel::{Limits, Snapshot, replay};

const CATEGORY: &str = include_str!("../../../examples/category.ht");
const TWO_POINTS: &str = include_str!("../../../examples/two_points.ht");
const TWO_OPEN_SITE: &str = include_str!("../../../examples/two_open_site.ht");

fn run(text: &str) -> (Snapshot, Vec<hyperion_front::Obligation>) {
    let (bytes, obligations) = compile_with_obligations(text).expect("elaboration");
    let snapshot = replay(&bytes, &Limits::default()).expect("replay");
    (snapshot, obligations)
}

fn find(snapshot: &Snapshot, name: &str) -> usize {
    (0..snapshot.len())
        .find(|index| snapshot.name(*index) == Some(name))
        .unwrap_or_else(|| panic!("missing declaration {name}"))
}

#[test]
fn category_declaration_expands_and_replays() {
    let (snapshot, obligations) = run(CATEGORY);
    // The record type and the record value are both checked by the kernel.
    let record_type = find(&snapshot, "C-type");
    let record = find(&snapshot, "C");
    assert_eq!(snapshot.is_opaque(record_type), Some(false));
    assert_eq!(snapshot.is_opaque(record), Some(false));
    // The two obligations are opaque and carry stable names.
    let names: Vec<&str> = obligations.iter().map(|item| item.name.as_str()).collect();
    assert_eq!(names, vec!["C_unit", "C_assoc"]);
    assert!(obligations.iter().all(|item| item.status == "open"));
    assert_eq!(obligations[0].declaration, "C");
    let unit = find(&snapshot, "C_unit");
    assert_eq!(snapshot.is_opaque(unit), Some(true));
}

#[test]
fn missing_field_term_becomes_an_obligation() {
    let source = "(axiom A (U 0))
        (category D (at 1)
          (field carrier (U 0) A)
          (field segal (U 0)))";
    let (snapshot, obligations) = run(source);
    let names: Vec<&str> = obligations.iter().map(|item| item.name.as_str()).collect();
    assert_eq!(names, vec!["D_segal"]);
    // Without every field the record value is not emitted.
    assert!((0..snapshot.len()).all(|index| snapshot.name(index) != Some("D")));
    let obligation = find(&snapshot, "D_segal");
    assert_eq!(snapshot.is_opaque(obligation), Some(true));
}

#[test]
fn unknown_field_is_rejected() {
    let source = "(category E (at 1) (field carriers (U 0)))";
    let error = compile_with_obligations(source).expect_err("unknown field");
    assert!(error.contains("has no field carriers"), "{error}");
}

#[test]
fn every_declaration_class_expands() {
    let source = "(axiom A (U 0))
        (axiom P (pi (x A) (U 0)))
        (geom g (at 1) (field inverse (U 0) A) (field direct (U 0) A)
          (field adjunction (P A) (axiom-x)) (field left-exact (U 0) A))";
    // `axiom-x` does not exist: elaboration must fail, not silently pass.
    assert!(compile_with_obligations(source).is_err());

    let source = "(axiom A (U 0))
        (geometry G (at 1) (field tests (U 0) A) (field finite-limits (U 0) A)
          (field idempotent (U 0) A) (field admissible (U 0) A))";
    let (snapshot, _) = run(source);
    find(&snapshot, "G-type");
    find(&snapshot, "G");
}

#[test]
fn samples_replay_from_a_cold_snapshot() {
    for (name, text) in [("two_points", TWO_POINTS), ("two_open_site", TWO_OPEN_SITE)] {
        let (snapshot, obligations) = run(text);
        assert!(!snapshot.is_empty(), "{name} produced no declarations");
        assert!(!obligations.is_empty(), "{name} produced no obligations");
        for obligation in &obligations {
            let index = find(&snapshot, &obligation.name);
            assert_eq!(snapshot.is_opaque(index), Some(true), "{}", obligation.name);
        }
    }
}
