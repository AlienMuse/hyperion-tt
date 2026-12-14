//! F1: topoi and derived geometry (T01/T02/G01/D01).

use hyperion_front::compile;
use hyperion_kernel::{Limits, replay};

const TOPOSLIB: &str = include_str!("../../../examples/toposlib.ht");
const T01: &str = include_str!("../../../examples/t01.ht");
const T02: &str = include_str!("../../../examples/t02.ht");
const G01: &str = include_str!("../../../examples/g01.ht");
const D01: &str = include_str!("../../../examples/d01.ht");

fn snapshot(source: &str) -> hyperion_kernel::Snapshot {
    let bytes = compile(source).expect("elaboration");
    replay(&bytes, &Limits::default()).expect("replay")
}

fn names(snapshot: &hyperion_kernel::Snapshot) -> Vec<String> {
    (0..snapshot.len())
        .filter_map(|index| snapshot.name(index).map(str::to_owned))
        .collect()
}

fn has_all(snapshot: &hyperion_kernel::Snapshot, expected: &[&str]) {
    let names = names(snapshot);
    for name in expected {
        assert!(names.iter().any(|n| n == name), "missing {name}");
    }
}

#[test]
fn f1_toposlib_replays_without_axioms() {
    let snapshot = snapshot(TOPOSLIB);
    has_all(
        &snapshot,
        &[
            "lexLocalization",
            "geomMorphism",
            "twoOpenSite",
            "twoSite",
            "descentData",
            "structureSheaf",
            "derivedAffine",
            "derivedScheme",
        ],
    );
    for index in 0..snapshot.len() {
        assert_eq!(snapshot.is_opaque(index), Some(false));
    }
}

#[test]
fn f1_t01_identity_localization_and_geometric_morphism() {
    let snapshot = snapshot(T01);
    has_all(&snapshot, &["identity-localization", "identity-geom"]);
}

#[test]
fn f1_t02_descent_glues_and_is_unique() {
    let snapshot = snapshot(T02);
    has_all(
        &snapshot,
        &[
            "site-sections-zero",
            "matching-family",
            "descent-glue",
            "descent-glue-is-matching",
            "descent-unique",
        ],
    );
    // The uniqueness statement is the path from the glued section to the
    // matching pair, at arbitrary data.
    let index = names(&snapshot)
        .iter()
        .position(|n| n == "descent-unique")
        .unwrap();
    let ty = snapshot.ty(index).expect("type");
    assert!(ty.starts_with("(Π "), "{ty}");
    assert!(ty.contains("PathP"), "{ty}");
}

#[test]
fn f1_g01_structure_restriction_composes() {
    let snapshot = snapshot(G01);
    has_all(&snapshot, &["bool-structure", "structure-restriction"]);
}

#[test]
fn f1_d01_local_affine_atlas() {
    let snapshot = snapshot(D01);
    has_all(
        &snapshot,
        &[
            "two-charts",
            "chart-at-zero",
            "atlas-at-zero",
            "atlas-at-zero-is-the-chart",
            "gluing-at-zero-one",
        ],
    );
}
