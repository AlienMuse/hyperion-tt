//! Higher inductive types (HIT.0–HIT.5, TY.26, CV.18): the sample library
//! replays from cold, its judgemental equations hold, and every schema rule
//! rejects the declaration it exists to reject.

use hyperion_front::compile;
use hyperion_kernel::{Failure, Limits, Snapshot, replay};

const HITS: &str = include_str!("../../../examples/hits.ht");

fn run(source: &str) -> Result<Snapshot, Failure> {
    let bytes = compile(source).expect("elaboration");
    replay(&bytes, &Limits::default())
}

fn rule(source: &str) -> String {
    run(source).expect_err("rejected").rule().to_owned()
}

const CIRCLE: &str = "
(data S1 () 0
  (base () () [])
  (loop () (i) (wall (eq i 0) (con S1 base () () ()) (wall (eq i 1) (con S1 base () () ()) []))))
(def base S1 (con S1 base () () ()))
(def loop (path (i) S1 base base) (plam (i) (con S1 loop () () (i))))";

#[test]
fn the_hit_library_replays() {
    // Circle and cover, hcomp elimination, truncation (with transport along
    // `ua not`), suspension, pushout, torus, set quotient.
    assert_eq!(run(HITS).expect("hits").len(), 31);
}

#[test]
fn transport_along_loop_is_not() {
    // `winding-is-false` is `refl`: the eliminator computes on the path
    // constructor and the universe transports along `ua not`.
    let snapshot = run(HITS).expect("hits");
    let index = (0..snapshot.len())
        .find(|&i| snapshot.name(i) == Some("winding"))
        .expect("winding");
    assert_eq!(snapshot.normal(index).as_deref(), Some("false"));
}

#[test]
fn a_constructor_reduces_on_its_boundary() {
    let source = format!(
        "{CIRCLE}
         (def at-zero (path (k) S1 (con S1 loop () () (d0)) base) (plam (k) base))"
    );
    assert_eq!(run(&source).expect("boundary").len(), 4);
}

#[test]
fn composition_in_a_constant_hit_family_is_a_formal_hcomp() {
    // CHM: `comp^i S1 [] base` is the hcomp constructor with an empty
    // system, not `base`; accepting `refl` here would be a regularity
    // equation the model does not validate.
    let source = format!(
        "{CIRCLE}
         (def c (path (k) S1 (comp (i) S1 base []) base) (plam (k) base))"
    );
    assert_eq!(rule(&source), "TY.17");
}

#[test]
fn a_boundary_must_be_the_whole_cube() {
    let source = "(data Bad () 0
      (pt () () [])
      (half () (i) (wall (eq i 0) (con Bad pt () () ()) [])))";
    assert_eq!(rule(source), "HIT.2");
}

#[test]
fn the_type_must_occur_strictly_positively() {
    let source = "(data Bad () 0 (mk ((f (pi (x Bad) Bool))) () []))";
    assert_eq!(rule(source), "HIT.3");
}

#[test]
fn a_path_argument_must_join_recursive_arguments() {
    let source = "(data Bad ((A (U 0))) 0
      (mk ((a A) (b A) (p (path (k) (Bad A) a b))) () []))";
    assert_eq!(rule(source), "HIT.3");
}

#[test]
fn a_boundary_must_stay_in_the_schema() {
    // A boundary applying a function to a recursive argument is outside the
    // grammar that keeps transport well founded.
    let source = "(data Bad () 0
      (pt () () [])
      (seg ((x Bad)) (i) (wall (eq i 0) x (wall (eq i 1) (app (lam (y) y) x) []))))";
    assert_eq!(rule(source), "HIT.2");
    // A boundary may only mention earlier constructors.
    let source = "(data Bad () 0
      (seg () (i) (wall (eq i 0) (con Bad pt () () ()) (wall (eq i 1) (con Bad pt () () ()) [])))
      (pt () () []))";
    assert_eq!(rule(source), "HIT.2");
}

#[test]
fn boundary_walls_must_agree_at_the_corners() {
    // At (i = 0, j = 0) the walls give `a` and `b`.
    let source = "(data Bad () 0
      (a () () [])
      (b () () [])
      (sq () (i j)
        (wall (eq i 0) (con Bad a () () ()) (wall (eq i 1) (con Bad a () () ())
        (wall (eq j 0) (con Bad b () () ()) (wall (eq j 1) (con Bad a () () ()) []))))))";
    assert_eq!(rule(source), "GL.4");
}

#[test]
fn a_case_must_match_the_boundary() {
    // The loop case must be a loop at the base case's value.
    let source = format!(
        "{CIRCLE}
         (def bad (pi (x S1) Bool) (lam (x) (hit-elim (y) Bool x true (plam (i) false))))"
    );
    assert_eq!(rule(&source), "TY.17");
    let source = format!(
        "{CIRCLE}
         (def bad (pi (x S1) Bool) (lam (x) (hit-elim (y) Bool x true)))"
    );
    assert_eq!(rule(&source), "HIT.5");
}

#[test]
fn constructors_take_their_arguments() {
    let source = format!("{CIRCLE} (def bad S1 (con S1 loop () () ()))");
    assert_eq!(rule(&source), "HIT.2");
}

#[test]
fn htrans_needs_a_family_constant_on_its_face() {
    // On ⊤ the family must not move; `ua not` moves.
    let source = format!(
        "{}
         (def bad Bool (htrans (i) (papp uan i) (top) true))",
        &HITS[..HITS.find("(def code ").expect("uan")]
    );
    assert_eq!(rule(&source), "TY.26");
}
