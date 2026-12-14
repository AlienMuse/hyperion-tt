//! Univalence as a theorem: `ua` is an equivalence (`examples/ua-two-sided.ht`).
//!
//! The route goes through the two-sided `ua` and the section of univalence,
//! then Cubical Agda's `lemIso` turns the two-sided inverse into contractible
//! fibres. The library needs a face to be its branches whatever the width of the
//! context it was compiled in (FC.11) and conversion through a system split
//! (CV.19). Its last proofs have normal forms that are small as shared graphs
//! but far beyond any read-back as trees: replay shares restrictions and
//! read-backs (KN.10) and records such normal forms folded (RS.9).

use hyperion_front::compile;
use hyperion_kernel::{Failure, Limits, Snapshot, replay};

const LIBRARY: &str = include_str!("../../../examples/ua-two-sided.ht");

fn run(source: &str, steps: u64) -> Result<Snapshot, Failure> {
    let bytes = compile(source).expect("elaboration");
    replay(
        &bytes,
        &Limits {
            steps,
            ..Limits::default()
        },
    )
}

fn index(snapshot: &Snapshot, name: &str) -> usize {
    (0..snapshot.len())
        .find(|&position| snapshot.name(position) == Some(name))
        .unwrap_or_else(|| panic!("no declaration {name}"))
}

fn atom(snapshot: &Snapshot, name: &str) -> String {
    format!("g{}", index(snapshot, name))
}

#[test]
fn the_univalence_library_replays_in_an_eighth_of_the_budget() {
    // Rule set 12 spent 6.4 million of the default 8 million steps on
    // `ua-eq-ua2` alone, all of it reading back the normal form, and ran out
    // on `path-to-equiv-ua2`, whose full normal form takes 590 million. The
    // whole library, `univalence` included, now takes about 0.92 million.
    let snapshot = run(LIBRARY, 1_000_000).expect("library");
    for name in [
        "ua-id-equiv",
        "ua-path-to-equiv",
        "ua-eq-ua2",
        "path-to-equiv-ua2",
        "ua-section",
        "ua-id",
        "iso-fiber-path",
        "iso-is-equiv",
        "ua-is-equiv",
        "univalence",
    ] {
        index(&snapshot, name);
    }
}

#[test]
fn ua_is_an_equivalence() {
    let snapshot = run(LIBRARY, 8_000_000).expect("library");
    let contr = atom(&snapshot, "is-contr1");
    // Every fibre `Σ (e : Equiv A B). ua e = P` is contractible.
    let ty = snapshot
        .ty(index(&snapshot, "ua-is-equiv"))
        .expect("statement");
    let fibre =
        format!("({contr} (Σ ((g4 #2) #1) (PathP (PathP U0 #3 #2) (((g19 #3) #2) #0) #1)))");
    assert_eq!(ty, format!("(Π U0 (Π U0 (Π (PathP U0 #1 #0) {fibre})))"));
    assert_eq!(atom(&snapshot, "Equiv"), "g4");
    assert_eq!(atom(&snapshot, "ua"), "g19");
    // `univalence`: some map out of `Equiv A B` with contractible fibres; it is `ua`.
    let index = index(&snapshot, "univalence");
    let ty = snapshot.ty(index).expect("statement");
    assert!(
        ty.starts_with("(Π U0 (Π U0 (Σ (Π ((g4 #1) #0) (PathP U0 #2 #1))"),
        "{ty}"
    );
    let witness = format!(
        "(λ (λ ⟨(λ (((g19 #2) #1) #0)), (({} #1) #0)⟩))",
        atom(&snapshot, "ua-is-equiv")
    );
    assert_eq!(snapshot.normal(index), Some(witness));
}

#[test]
fn the_fibre_cubes_and_the_inverses_are_checked() {
    // A wall of `sq1` pointed at the other fibre point breaks TY.18.
    let wall = LIBRARY.replacen("(papp (app s (papp p1 ", "(papp (app s (papp p0 ", 1);
    assert_ne!(wall, LIBRARY);
    assert_eq!(run(&wall, 8_000_000).expect_err("rejected").rule(), "TY.18");
    // Section and retraction swapped do not even have the right types.
    let swapped = LIBRARY.replacen(
        "(lam (P) (ua-section A B P)) (lam (e) (path-to-equiv-ua A B e))",
        "(lam (e) (path-to-equiv-ua A B e)) (lam (P) (ua-section A B P))",
        1,
    );
    assert_ne!(swapped, LIBRARY);
    assert_eq!(
        run(&swapped, 8_000_000).expect_err("rejected").rule(),
        "CV.2"
    );
}

#[test]
fn a_proof_past_the_read_back_budget_is_recorded_folded() {
    let snapshot = run(LIBRARY, 1_000_000).expect("library");
    let normal = snapshot
        .normal(index(&snapshot, "ua-section"))
        .expect("normal form");
    // `concat-path (ua (pte P)) (ua2 (pte P)) P (ua-eq-ua2 …) (ua-path-to-equiv …)`
    // with the earlier declarations as atoms.
    for name in ["concat-path", "ua-eq-ua2", "ua-path-to-equiv"] {
        assert!(
            normal.contains(&atom(&snapshot, name)),
            "{name} in {normal}"
        );
    }
    assert!(normal.len() < 1_000, "{normal}");
}

#[test]
fn a_normal_form_within_the_budget_is_still_computed_in_full() {
    let source = format!(
        "{LIBRARY}
         (def refl-normal (pi (A (U 0)) (path (i) (U 0) A A)) (lam (A) (refl-U A)))"
    );
    let snapshot = run(&source, 8_000_000).expect("library");
    let refl = snapshot.normal(index(&snapshot, "refl-normal"));
    assert_eq!(refl.as_deref(), Some("(λ (λdim #0))"));
    // Every earlier declaration unfolds: no atom is left in the full form.
    let retraction = snapshot
        .normal(index(&snapshot, "path-to-equiv-ua"))
        .expect("normal form");
    let atoms = retraction
        .as_bytes()
        .windows(2)
        .any(|pair| pair[0] == b'g' && pair[1].is_ascii_digit());
    assert!(!atoms, "{retraction}");
}

#[test]
fn a_normal_form_past_the_depth_limit_is_recorded_folded() {
    // `n300 = suc^300 zero` reads back past the depth limit 256. Rule set 12
    // rejected the package; the folded record is `suc n299`.
    // Reading back to depth 256 needs more stack than a debug test thread has,
    // as for `limits::deep_type_hits_the_depth_limit`.
    let handle = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let mut source = String::from("(def n0 Nat zero)");
            for k in 1..=300 {
                source.push_str(&format!("\n(def n{k} Nat (suc n{}))", k - 1));
            }
            let snapshot = run(&source, 8_000_000).expect("chain");
            (snapshot.normal(3), snapshot.normal(300))
        })
        .expect("spawn");
    let (short, long) = handle.join().expect("join");
    assert_eq!(short.as_deref(), Some("(suc (suc (suc zero)))"));
    assert_eq!(long.as_deref(), Some("(suc g299)"));
}

const SPLIT_TYPE: &str = "
(def split-path
  (pi (A (U 0))
    (path (k) (path (i) (U 0) A Bool)
      (plam (i) (system A Bool (eq i 0)))
      (plam (i) (system A RIGHT (eq i 0)))))
  (lam (A) (plam (k) (plam (i) (system A Bool (eq i 0))))))";

#[test]
fn a_split_whose_branches_agree_is_that_value() {
    // CV.19: `fsplit (i = 1) Bool Bool` is `Bool` where `i` is undecided.
    let source = SPLIT_TYPE.replace("RIGHT", "(system Bool Bool (eq i 1))");
    run(&source, 8_000_000).expect("split with agreeing branches");
}

#[test]
fn a_split_whose_branches_differ_is_not_converted() {
    // `fsplit (i = 1) Bool A` agrees with `Bool` at both ends of `i`, yet is
    // `A` inside; it must not be identified with `Bool`.
    let source = SPLIT_TYPE.replace("RIGHT", "(system Bool A (eq i 1))");
    let failure = run(&source, 8_000_000).expect_err("rejected");
    assert_eq!(failure.rule(), "TY.17");
}
