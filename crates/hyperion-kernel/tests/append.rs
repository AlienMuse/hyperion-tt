mod common;

use common::Builder;
use hyperion_kernel::{Limits, replay};

fn package_a() -> Builder {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    b.decl("t", bool_ty, true_);
    b
}

#[test]
fn append_extends_the_snapshot() {
    let snapshot = replay(&package_a().bytes(), &Limits::default()).expect("A");
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let global = b.node(5, &[0]);
    b.decl("u", bool_ty, global);
    let extended = snapshot.append(&b.bytes(), &Limits::default()).expect("B");
    assert_eq!(extended.len(), 2);
    assert_eq!(extended.normal(1).as_deref(), Some("true"));
}

#[test]
fn failed_append_leaves_the_prefix_untouched() {
    let snapshot = replay(&package_a().bytes(), &Limits::default()).expect("A");
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let nat = b.node(13, &[]);
    b.decl("bad", bool_ty, nat);
    assert!(snapshot.append(&b.bytes(), &Limits::default()).is_err());
    assert_eq!(snapshot.len(), 1);
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn appended_package_can_reference_earlier_globals() {
    let snapshot = replay(&package_a().bytes(), &Limits::default()).expect("A");
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let global = b.node(5, &[0]);
    let suc = b.node(15, &[global]);
    b.decl("bad", bool_ty, suc);
    let failure = snapshot
        .append(&b.bytes(), &Limits::default())
        .expect_err("suc of Bool");
    assert!(
        failure.rule() == "TY.12"
            || failure.rule() == "CV.2"
            || failure.kind() == hyperion_kernel::Kind::IllTyped
    );
}
