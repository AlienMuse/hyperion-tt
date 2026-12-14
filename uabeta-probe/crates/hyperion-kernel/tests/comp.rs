mod common;

use common::{Builder, run};
use hyperion_kernel::{Kind, Limits, replay};

#[test]
fn hcomp_with_top_wall_computes() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let top = b.node(28, &[]);
    let empty = b.node(35, &[]);
    let wall = b.node(36, &[top, true_, empty]);
    let comp = b.node(34, &[bool_ty, true_, wall]);
    b.decl("c", bool_ty, comp);
    let snapshot = run(&b).expect("hcomp");
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn wall_faces_must_not_mention_the_composition_dimension() {
    // `comp^i Bool [i=1 ↦ true] false` is not a CCHM composite: faces live in
    // the context without `i` (TY.25). Accepting it would let a face at the
    // top endpoint pick an arbitrary value.
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let false_ = b.node(3, &[]);
    let true_ = b.node(2, &[]);
    let at_one = b.node(30, &[0, 1]);
    let empty = b.node(35, &[]);
    let wall = b.node(36, &[at_one, true_, empty]);
    let comp = b.node(34, &[bool_ty, false_, wall]);
    b.decl("c", bool_ty, comp);
    let failure = run(&b).expect_err("face mentions the composition dimension");
    assert_eq!(failure.rule(), "TY.25");
}

#[test]
fn constant_transport_is_identity() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let empty = b.node(35, &[]);
    let comp = b.node(34, &[bool_ty, true_, empty]);
    b.decl("c", bool_ty, comp);
    let snapshot = run(&b).expect("transport");
    assert_eq!(snapshot.normal(0).as_deref(), Some("true"));
}

#[test]
fn base_wall_agreement_is_checked() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let top = b.node(28, &[]);
    let empty = b.node(35, &[]);
    let wall = b.node(36, &[top, false_, empty]);
    let comp = b.node(34, &[bool_ty, true_, wall]);
    b.decl("c", bool_ty, comp);
    let failure = run(&b).expect_err("base disagreement");
    assert_eq!(failure.rule(), "TY.18");
}

#[test]
fn base_wall_agreement_accepts_equal_values() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let top = b.node(28, &[]);
    let empty = b.node(35, &[]);
    let wall = b.node(36, &[top, true_, empty]);
    let comp = b.node(34, &[bool_ty, true_, wall]);
    b.decl("c", bool_ty, comp);
    run(&b).expect("agreement");
}

#[test]
fn non_constant_family_stays_stuck() {
    // comp over a neutral type variable is not reducible.
    let mut b = Builder::new();
    let univ = b.node(0, &[0]);
    let var0 = b.node(4, &[0]);
    let var1 = b.node(4, &[1]);
    let empty = b.node(35, &[]);
    let comp = b.node(34, &[var1, var0, empty]);
    let inner_pi = b.node(6, &[var0, var1]);
    let outer_pi = b.node(6, &[univ, inner_pi]);
    let lam_inner = b.node(7, &[comp]);
    let lam_outer = b.node(7, &[lam_inner]);
    b.decl("f", outer_pi, lam_outer);
    let snapshot = run(&b).expect("stuck comp");
    let normal = snapshot.normal(0).expect("normal");
    assert!(normal.contains("comp"), "normal form: {normal}");
}

#[test]
fn face_term_in_term_position_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let face = b.node(28, &[]);
    b.decl("x", bool_ty, face);
    let failure = run(&b).expect_err("face as term");
    assert_eq!(failure.rule(), "SC.0");
}

#[test]
fn unbound_face_dimension_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let face = b.node(30, &[5, 1]);
    let empty = b.node(35, &[]);
    let wall = b.node(36, &[face, true_, empty]);
    let comp = b.node(34, &[bool_ty, true_, wall]);
    b.decl("c", bool_ty, comp);
    let failure = run(&b).expect_err("unbound face dim");
    assert_eq!(failure.kind(), Kind::IllScoped);
}

#[test]
fn comp_requires_rule_version_three() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let empty = b.node(35, &[]);
    let comp = b.node(34, &[bool_ty, true_, empty]);
    b.decl("c", bool_ty, comp);
    let mut bytes = b.bytes();
    bytes[6..8].copy_from_slice(&2u16.to_le_bytes());
    let failure = replay(&bytes, &Limits::default()).expect_err("rules 2 cannot use comp");
    assert_eq!(failure.rule(), "FMT.4");
}

#[test]
fn the_internal_hit_parameter_tag_is_rejected_in_packages() {
    // `hparam` (tag 74) only exists in terms the kernel builds for HIT
    // transport; a package may not contain it (FMT.4).
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let zero = b.node(19, &[]);
    let param = b.node(74, &[bool_ty, zero, 0]);
    b.decl("c", bool_ty, param);
    let failure = run(&b).expect_err("internal tag");
    assert_eq!(failure.rule(), "FMT.4");
}
