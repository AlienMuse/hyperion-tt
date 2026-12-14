mod common;

use common::{Builder, run};
use hyperion_kernel::{Kind, Limits, replay};

#[test]
fn empty_package_is_valid() {
    let builder = Builder::new();
    let snapshot = run(&builder).expect("empty package");
    assert_eq!(snapshot.len(), 0);
}

#[test]
fn true_has_type_bool() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let value = b.node(2, &[]);
    b.decl("t", bool_ty, value);
    let snapshot = run(&b).expect("true : Bool");
    assert_eq!(snapshot.len(), 1);
    assert_eq!(snapshot.name(0), Some("t"));
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn true_is_not_a_nat() {
    let mut b = Builder::new();
    let nat = b.node(13, &[]);
    let value = b.node(2, &[]);
    b.decl("t", nat, value);
    let failure = run(&b).expect_err("true : Nat must fail");
    assert_eq!(failure.kind(), Kind::IllTyped);
}

#[test]
fn identity_function_and_application() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let pi = b.node(6, &[bool_ty, bool_ty]);
    let var = b.node(4, &[0]);
    let lam = b.node(7, &[var]);
    let annotated = b.node(18, &[lam, pi]);
    b.decl("id", pi, annotated);

    let true_ = b.node(2, &[]);
    let applied = b.node(8, &[annotated, true_]);
    b.decl("x", bool_ty, applied);

    let snapshot = run(&b).expect("identity");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(λ #0)"));
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}

#[test]
fn dependent_pair_and_projection() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let sigma = b.node(9, &[bool_ty, bool_ty]);
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let pair = b.node(10, &[true_, false_]);
    let annotated = b.node(18, &[pair, sigma]);
    let first = b.node(11, &[annotated]);
    b.decl("fst", bool_ty, first);

    let snapshot = run(&b).expect("pair");
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn bool_elimination_computes() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let elim = b.node(16, &[bool_ty, true_, false_, true_]);
    b.decl("e", bool_ty, elim);
    let snapshot = run(&b).expect("bool-elim");
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn bool_elimination_requires_a_type_family() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let not_a_type = b.node(2, &[]);
    let elim = b.node(16, &[not_a_type, true_, false_, true_]);
    b.decl("e", bool_ty, elim);
    let failure = run(&b).expect_err("motive true is not a type family");
    assert_eq!(failure.kind(), Kind::IllTyped);
}

#[test]
fn nat_elimination_with_step_computes() {
    let mut b = Builder::new();
    let nat = b.node(13, &[]);
    let zero = b.node(14, &[]);
    let suc_zero = b.node(15, &[zero]);
    let ih = b.node(4, &[0]);
    let suc_ih = b.node(15, &[ih]);
    let step = b.node(7, &[suc_ih]);
    let step = b.node(7, &[step]);
    let elim = b.node(17, &[nat, zero, step, suc_zero]);
    b.decl("pred", nat, elim);
    let snapshot = run(&b).expect("nat-elim");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(suc zero)"));
}

#[test]
fn unbound_variable_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let var = b.node(4, &[0]);
    b.decl("x", bool_ty, var);
    let failure = run(&b).expect_err("unbound variable");
    assert_eq!(failure.kind(), Kind::IllScoped);
}

#[test]
fn forward_global_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let global = b.node(5, &[1]);
    b.decl("a", bool_ty, global);
    let failure = run(&b).expect_err("forward global");
    assert_eq!(failure.kind(), Kind::IllScoped);
}

#[test]
fn universe_levels_are_explicit() {
    let mut b = Builder::new();
    let u0 = b.node(0, &[0]);
    let u1 = b.node(0, &[1]);
    b.decl("u", u1, u0);
    run(&b).expect("U0 : U1");

    let mut b = Builder::new();
    let u0 = b.node(0, &[0]);
    b.decl("u", u0, u0);
    let failure = run(&b).expect_err("U0 is not : U0");
    assert_eq!(failure.kind(), Kind::IllTyped);
}

#[test]
fn bad_magic_is_encoding_error() {
    let mut bytes = Builder::new().bytes();
    bytes[..4].copy_from_slice(b"XXXX");
    let failure = replay(&bytes, &Limits::default()).expect_err("bad magic");
    assert_eq!(failure.kind(), Kind::InvalidEncoding);
    assert_eq!(failure.rule(), "FMT.1");
}

#[test]
fn trailing_byte_is_encoding_error() {
    let mut bytes = Builder::new().bytes();
    bytes.push(0);
    let failure = replay(&bytes, &Limits::default()).expect_err("trailing byte");
    assert_eq!(failure.rule(), "FMT.7");
}

#[test]
fn forward_child_is_encoding_error() {
    let mut b = Builder::new();
    b.node(11, &[1]);
    b.node(1, &[]);
    b.decl("x", 1, 0);
    let failure = run(&b).expect_err("forward child");
    assert_eq!(failure.rule(), "FMT.5");
}

#[test]
fn truncated_package_is_encoding_error() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    b.decl("t", bool_ty, true_);
    let mut bytes = b.bytes();
    bytes.pop();
    let failure = replay(&bytes, &Limits::default()).expect_err("truncated");
    assert_eq!(failure.kind(), Kind::InvalidEncoding);
}

#[test]
fn annotation_mismatch_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let nat = b.node(13, &[]);
    let true_ = b.node(2, &[]);
    let annotated = b.node(18, &[true_, nat]);
    b.decl("t", bool_ty, annotated);
    let failure = run(&b).expect_err("annotation mismatch");
    assert_eq!(failure.rule(), "TY.15");
}
