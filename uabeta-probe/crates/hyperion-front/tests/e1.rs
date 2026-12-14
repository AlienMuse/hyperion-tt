//! E1: the category-theory library (functors, natural transformations,
//! presheaves, Yoneda, products and pullbacks).

use hyperion_front::{compile, compile_with_obligations};
use hyperion_kernel::{Limits, replay};

const CATLIB: &str = include_str!("../../../examples/catlib.ht");
const YONEDA: &str = include_str!("../../../examples/yoneda.ht");
const PRODUCT: &str = include_str!("../../../examples/product_pullback.ht");
const SQUARE: &str = include_str!("../../../examples/identity_local_square.ht");

fn snapshot(source: &str) -> hyperion_kernel::Snapshot {
    let bytes = compile(source).expect("elaboration");
    replay(&bytes, &Limits::default()).expect("replay")
}

fn names(snapshot: &hyperion_kernel::Snapshot) -> Vec<String> {
    (0..snapshot.len())
        .filter_map(|index| snapshot.name(index).map(str::to_owned))
        .collect()
}

#[test]
fn e1_catlib_replays_without_axioms() {
    let snapshot = snapshot(CATLIB);
    let names = names(&snapshot);
    for expected in [
        "Category",
        "functor",
        "nat",
        "identity-functor",
        "const-functor",
        "nat-identity",
        "nat-square",
        "preSheaf",
        "representable",
        "preNat",
        "yoneda-forward",
        "yoneda-backward",
        "yoneda-round-trip-forward",
        "yoneda-round-trip-backward",
        "prod",
        "prod-map",
        "prod-eta",
        "pb",
        "pb-map",
        "pb-eta",
        "accessible",
    ] {
        assert!(names.iter().any(|n| n == expected), "missing {expected}");
    }
    for index in 0..snapshot.len() {
        assert_eq!(snapshot.is_opaque(index), Some(false));
    }
}

#[test]
fn e1_yoneda_sample_replays_and_round_trips_apply() {
    let snapshot = snapshot(YONEDA);
    let names = names(&snapshot);
    for expected in ["yoneda-eval", "yoneda-round-trip-1", "yoneda-round-trip-2"] {
        assert!(names.iter().any(|n| n == expected), "missing {expected}");
    }
    let index = names
        .iter()
        .position(|n| n == "yoneda-round-trip-1")
        .unwrap();
    let ty = snapshot.ty(index).expect("type");
    assert!(ty.starts_with("(PathP "), "{ty}");
    assert_eq!(snapshot.is_opaque(index), Some(false));
}

#[test]
fn e1_yoneda_obligations_read_back() {
    let (_bytes, obligations) = compile_with_obligations(YONEDA).expect("elaboration");
    let names: Vec<&str> = obligations.iter().map(|o| o.name.as_str()).collect();
    assert!(names.contains(&"YC_accessible"), "{names:?}");
    assert_eq!(names.len(), 1, "{names:?}");
    assert!(obligations.iter().all(|o| o.status == "open"));
}

#[test]
fn e1_product_pullback_sample_applies_the_universal_property() {
    let snapshot = snapshot(PRODUCT);
    let names = names(&snapshot);
    for expected in [
        "bool-square",
        "bool-square-fst",
        "bool-square-snd",
        "bool-square-eta",
        "pb-point",
        "pb-point-fst",
        "pb-point-snd",
        "pb-point-commutes",
        "pb-eta-applied",
    ] {
        assert!(names.iter().any(|n| n == expected), "missing {expected}");
    }
}

#[test]
fn e1_identity_local_square_sample_replays() {
    let snapshot = snapshot(SQUARE);
    let names = names(&snapshot);
    for expected in [
        "id-square",
        "id-square-composite",
        "identity-square-commutes",
        "identity-naturality-square",
    ] {
        assert!(names.iter().any(|n| n == expected), "missing {expected}");
    }
}
