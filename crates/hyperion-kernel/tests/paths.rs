mod common;

use common::{Builder, run};
use hyperion_kernel::{Kind, Limits, replay};

fn path_of(b: &mut Builder, left: u32, right: u32) -> u32 {
    let bool_ty = b.node(1, &[]);
    b.node(25, &[bool_ty, left, right])
}

#[test]
fn reflexivity_path_is_accepted() {
    let mut b = Builder::new();
    let true_ = b.node(2, &[]);
    let path_ty = path_of(&mut b, true_, true_);
    let body = b.node(26, &[true_]);
    b.decl("refl", path_ty, body);
    let snapshot = run(&b).expect("refl path");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(λdim true)"));
}

#[test]
fn path_formation_needs_no_inhabitant() {
    let mut b = Builder::new();
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let path_ty = path_of(&mut b, true_, false_);
    let u0 = b.node(0, &[0]);
    let annotated = b.node(18, &[path_ty, u0]);
    b.decl("p", u0, annotated);
    run(&b).expect("path type is a type");
}

#[test]
fn endpoint_mismatch_is_rejected() {
    let mut b = Builder::new();
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let path_ty = path_of(&mut b, true_, false_);
    let body = b.node(26, &[true_]);
    b.decl("p", path_ty, body);
    let failure = run(&b).expect_err("right endpoint mismatch");
    assert_eq!(failure.rule(), "TY.17");
}

#[test]
fn path_application_computes() {
    let mut b = Builder::new();
    let true_ = b.node(2, &[]);
    let path_ty = path_of(&mut b, true_, true_);
    let body = b.node(26, &[true_]);
    b.decl("p", path_ty, body);
    let global = b.node(5, &[0]);
    let dim0 = b.node(19, &[]);
    let applied = b.node(27, &[global, dim0]);
    let bool_ty = 1;
    b.decl("at0", bool_ty, applied);
    let snapshot = run(&b).expect("path application");
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}

#[test]
fn path_identity_function() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let path_ty = b.node(25, &[bool_ty, true_, true_]);
    let pi = b.node(6, &[path_ty, path_ty]);
    let var = b.node(4, &[0]);
    let lam = b.node(7, &[var]);
    let annotated = b.node(18, &[lam, pi]);
    b.decl("pid", pi, annotated);
    let snapshot = run(&b).expect("path identity");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(λ #0)"));
}

#[test]
fn dimension_term_in_term_position_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let dim0 = b.node(19, &[]);
    b.decl("x", bool_ty, dim0);
    let failure = run(&b).expect_err("dimension as term");
    assert_eq!(failure.rule(), "SC.0");
}

#[test]
fn path_application_of_non_path_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let dim0 = b.node(19, &[]);
    let applied = b.node(27, &[true_, dim0]);
    b.decl("x", bool_ty, applied);
    let failure = run(&b).expect_err("apply a boolean");
    assert_eq!(failure.rule(), "TY.16");
}

#[test]
fn unbound_dimension_variable_is_rejected() {
    let mut b = Builder::new();
    let true_ = b.node(2, &[]);
    let path_ty = path_of(&mut b, true_, true_);
    let body = b.node(26, &[true_]);
    b.decl("p", path_ty, body);
    let global = b.node(5, &[0]);
    let dim = b.node(21, &[0]);
    let applied = b.node(27, &[global, dim]);
    b.decl("x", 1, applied);
    let failure = run(&b).expect_err("dangling dimension");
    assert_eq!(failure.kind(), Kind::IllScoped);
}

#[test]
fn old_rule_packages_reject_new_tags() {
    let mut b = Builder::new();
    b.node(19, &[]);
    b.decl("x", 0, 0);
    let mut bytes = b.bytes();
    bytes[6..8].copy_from_slice(&1u16.to_le_bytes());
    let failure = replay(&bytes, &Limits::default()).expect_err("tag needs rules 2");
    assert_eq!(failure.rule(), "FMT.4");
}
