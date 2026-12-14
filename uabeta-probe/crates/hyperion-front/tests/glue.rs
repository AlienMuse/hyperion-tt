use hyperion_front::compile;
use hyperion_kernel::{Kind, Limits, Snapshot, replay};

fn run(text: &str) -> Result<Snapshot, hyperion_kernel::Failure> {
    let bytes = compile(text).expect("elaboration");
    replay(&bytes, &Limits::default())
}

const IDENTITY_EQUIV: &str =
    "(def e (sigma (f (pi (x Bool) Bool)) (pi (x Bool) Bool)) (pair (lam (x) x) (lam (x) x)))";

#[test]
fn glue_at_top_reduces_to_partial_type() {
    let snapshot = run(&format!(
        "{IDENTITY_EQUIV}
         (def t (glue-type (top) Bool Bool e) true)"
    ))
    .expect("glue top");
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}

#[test]
fn glue_at_bottom_reduces_to_base_type() {
    let snapshot = run(&format!(
        "{IDENTITY_EQUIV}
         (def t (glue-type (bot) Bool Bool e) true)"
    ))
    .expect("glue bottom");
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}

#[test]
fn ua_path_has_computing_endpoints() {
    let snapshot = run(&format!(
        "{IDENTITY_EQUIV}
         (def ua (path (i) (U 0) Bool Bool)
           (plam (i) (glue-type (eq i 0) Bool Bool e)))"
    ))
    .expect("ua");
    assert_eq!(snapshot.len(), 2);
}

#[test]
fn glue_element_beta_on_a_stuck_face() {
    let snapshot = run(&format!(
        "{IDENTITY_EQUIV}
         (def q (path (i) Bool true true)
           (plam (i) (unglue (ann (glue (eq i 0) true true) (glue-type (eq i 0) Bool Bool e)))))"
    ))
    .expect("glue beta");
    assert_eq!(snapshot.normal(1).as_deref(), Some("(λdim true)"));
}

#[test]
fn glue_side_condition_is_checked() {
    let failure = run(&format!(
        "{IDENTITY_EQUIV}
         (def q (path (i) Bool true true)
           (plam (i) (unglue (ann (glue (eq i 0) true false) (glue-type (eq i 0) Bool Bool e)))))"
    ))
    .expect_err("side condition");
    assert_eq!(failure.rule(), "TY.20");
}

#[test]
fn non_inverse_equivalence_is_rejected() {
    let failure = run(
        "(def not (pi (b Bool) Bool) (lam (b) (bool-elim (x) Bool false true b)))
         (def bad (glue-type (top) Bool Bool (equiv (lam (b) b) not)) true)",
    )
    .expect_err("not a strict inverse");
    assert_eq!(failure.rule(), "TY.19");
}

#[test]
fn unglue_of_non_glue_is_rejected() {
    let failure = run("(def x Bool (unglue true))").expect_err("not a glue");
    assert_eq!(failure.rule(), "TY.21");
    assert_eq!(failure.kind(), Kind::IllTyped);
}
