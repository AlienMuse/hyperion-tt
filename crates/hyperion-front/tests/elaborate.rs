use hyperion_front::compile;
use hyperion_kernel::{Failure, Kind, Limits, Snapshot, replay};

fn run(text: &str) -> Result<Snapshot, Failure> {
    let bytes = compile(text).expect("elaboration");
    replay(&bytes, &Limits::default())
}

#[test]
fn identity_function() {
    let snapshot = run("(def id (pi (A (U 0)) (pi (x A) A)) (lam (A) (lam (x) x)))").expect("id");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(λ (λ #0))"));
}

#[test]
fn application_computes() {
    let snapshot = run("(def id (pi (A (U 0)) (pi (x A) A)) (lam (A) (lam (x) x)))
         (def t Bool (app (app id Bool) true))")
    .expect("app");
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}

#[test]
fn nat_elimination() {
    let snapshot = run(
        "(def step (pi (n Nat) (pi (ih Nat) Nat)) (lam (n) (lam (ih) (suc ih))))
         (def one Nat (nat-elim (n) Nat zero step (suc zero)))",
    )
    .expect("nat-elim");
    assert_eq!(snapshot.normal(1).as_deref(), Some("(suc zero)"));
}

#[test]
fn reflexivity_path() {
    let snapshot = run("(def p (path (i) Bool true true) (plam (i) true))").expect("path");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(λdim true)"));
}

#[test]
fn hcomp_top_wall() {
    let snapshot = run("(def c Bool (comp (i) Bool true (wall (top) true [])))").expect("hcomp");
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn transport_is_identity() {
    let snapshot = run("(def c Bool (comp (i) Bool true []))").expect("transport");
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn base_wall_mismatch() {
    let failure =
        run("(def c Bool (comp (i) Bool true (wall (eq i 0) false [])))").expect_err("mismatch");
    assert_eq!(failure.kind(), Kind::IllTyped);
}

#[test]
fn unbound_variable_is_rejected_by_elaboration() {
    assert!(compile("(def c Bool x)").is_err());
}

#[test]
fn dependent_pair() {
    let snapshot = run("(def p (sigma (x Bool) Bool) (pair true false))
         (def f Bool (fst p))")
    .expect("pair");
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}
