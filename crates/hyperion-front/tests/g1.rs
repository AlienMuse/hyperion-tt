//! G1: the Koszul pair of Q[t], the W x P^1 gluing, the condensed instance
//! and the joint theorem U01.

use hyperion_front::compile;
use hyperion_kernel::{Limits, replay};

const KOSZUL: &str = include_str!("../../../examples/koszul.ht");
const W_P1: &str = include_str!("../../../examples/w_p1.ht");
const CONDENSED: &str = include_str!("../../../examples/condensed.ht");
const U01: &str = include_str!("../../../examples/u01.ht");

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
fn g1_koszul_pair_replays_and_closes_the_joint_statement() {
    let snapshot = snapshot(KOSZUL);
    has_all(
        &snapshot,
        &[
            "KoszulPair",
            "bool-koszul",
            "koszul-dual",
            "koszul-dual-law",
            "koszul-joint",
        ],
    );
    // Everything is a definition, including the joint statement.
    let index = names(&snapshot)
        .iter()
        .position(|n| n == "koszul-joint")
        .unwrap();
    assert_eq!(snapshot.is_opaque(index), Some(false));
    let ty = snapshot.ty(index).expect("type");
    assert!(ty.starts_with("(Π "), "{ty}");
}

#[test]
fn g1_w_p1_glues_two_charts() {
    let snapshot = snapshot(W_P1);
    has_all(
        &snapshot,
        &[
            "p1-atlas",
            "chart-sections",
            "overlap-flag",
            "w-p1-atlas-checks",
            "w-overlap-matching",
            "w-p1-glued",
        ],
    );
}

#[test]
fn g1_condensed_profinite_site() {
    let snapshot = snapshot(CONDENSED);
    has_all(
        &snapshot,
        &[
            "profiniteSite",
            "bool-profinite",
            "level-zero-sections",
            "restriction-is-identity",
            "cover-matching",
        ],
    );
}

#[test]
fn g1_u01_cold_replays_from_an_empty_snapshot() {
    // The package must build from nothing: compile then replay with the
    // default limits, and every component must be present and definable.
    let bytes = compile(U01).expect("elaboration");
    let snapshot = replay(&bytes, &Limits::default()).expect("replay");
    has_all(
        &snapshot,
        &[
            "U01",
            "u01",
            "u01-koszul",
            "u01-joint-d",
            "u01-joint-s",
            "u01-atlas",
            "u01-condensed",
        ],
    );
    for name in ["U01", "u01", "u01-koszul", "u01-joint-d", "u01-atlas"] {
        let index = names(&snapshot).iter().position(|n| n == name).unwrap();
        assert_eq!(snapshot.is_opaque(index), Some(false), "{name}");
    }
    // The joint law is applied at the pair: the composite `d (s y)` is the
    // left endpoint of the checked path.
    let index = names(&snapshot)
        .iter()
        .position(|n| n == "u01-joint-d")
        .unwrap();
    let ty = snapshot.ty(index).expect("type");
    assert!(ty.starts_with("(Π "), "{ty}");
    assert!(ty.contains("PathP"), "{ty}");
}
