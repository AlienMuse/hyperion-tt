use hyperion_front::compile;
use hyperion_kernel::{Limits, Snapshot, replay};

fn run(text: &str) -> Result<Snapshot, hyperion_kernel::Failure> {
    let bytes = compile(text).expect("elaboration");
    replay(&bytes, &Limits::default())
}

const PRELUDE: &str = "
(def not (pi (b Bool) Bool) (lam (b) (bool-elim (x) Bool false true b)))
(def twice (pi (b Bool) (path (i) Bool (app not (app not b)) b))
  (lam (b) (bool-elim (x) (path (i) Bool (app not (app not x)) x)
     (plam (i) true) (plam (i) false) b)))
(def not4 (sigma (f (pi (b Bool) Bool))
           (sigma (g (pi (b Bool) Bool))
             (sigma (eta (pi (b Bool) (path (i) Bool (app g (app f b)) b)))
               (pi (a Bool) (path (i) Bool (app f (app g a)) a)))))
  (pair not (pair not (pair twice twice))))
(def uan (path (i) (U 0) Bool Bool)
  (plam (i) (glue-type (eq i 0) Bool Bool not4)))";

#[test]
fn pi_composition_transports_the_codomain() {
    let snapshot = run(&format!(
        "{PRELUDE}
         (def transported (pi (x Bool) Bool)
           (comp (i) (pi (x Bool) (papp uan i)) not []))
         (def at-true Bool (app transported true))
         (def at-false Bool (app transported false))"
    ))
    .expect("pi composition");
    assert_eq!(snapshot.normal(5).as_deref(), Some("true"));
    assert_eq!(snapshot.normal(6).as_deref(), Some("false"));
}

#[test]
fn sigma_composition_transports_both_projections() {
    let snapshot = run(&format!(
        "{PRELUDE}
         (def moved (sigma (x Bool) Bool)
           (comp (i) (sigma (x Bool) (papp uan i)) (pair true true) []))
         (def first Bool (fst moved))
         (def second Bool (snd moved))"
    ))
    .expect("sigma composition");
    assert_eq!(snapshot.normal(5).as_deref(), Some("true"));
    assert_eq!(snapshot.normal(6).as_deref(), Some("false"));
}

#[test]
fn path_composition_has_the_endpoint_walls() {
    let snapshot = run(&format!(
        "{PRELUDE}
         (def p0 (path (j) Bool false false) (plam (j) false))
         (def moved
           (path (j) Bool true true)
           (comp (i)
             (path (j) (papp uan i)
               (glue (eq i 0) false true)
               (glue (eq i 0) false true))
             p0 []))
         (def at0 Bool (papp moved d0))
         (def at1 Bool (papp moved d1))"
    ))
    .expect("path composition");
    assert_eq!(snapshot.normal(6).as_deref(), Some("true"));
    assert_eq!(snapshot.normal(7).as_deref(), Some("true"));
}

#[test]
fn pi_composition_with_a_dependent_domain() {
    let snapshot = run(&format!(
        "{PRELUDE}
         (def depf (pi (x Bool) Bool)
           (comp (i) (pi (x (papp uan i)) Bool) not []))
         (def dtrue Bool (app depf true))
         (def dfalse Bool (app depf false))"
    ))
    .expect("dependent pi composition");
    assert_eq!(snapshot.normal(5).as_deref(), Some("true"));
    assert_eq!(snapshot.normal(6).as_deref(), Some("false"));
}

#[test]
fn sigma_composition_with_a_dependent_first_component() {
    let snapshot = run(&format!(
        "{PRELUDE}
         (def sp (sigma (x Bool) (path (j) Bool true true))
           (comp (i)
             (sigma (x (papp uan i)) (path (j) Bool true true))
             (pair true (plam (j) true)) []))
         (def spfst Bool (fst sp))
         (def spsnd (path (j) Bool true true) (snd sp))"
    ))
    .expect("dependent sigma composition");
    assert_eq!(snapshot.normal(5).as_deref(), Some("false"));
    assert_eq!(snapshot.normal(6).as_deref(), Some("(λdim true)"));
}

#[test]
fn derived_fill_and_hcomp_compute_endpoints() {
    let snapshot = run("
(def p (path (i) Bool true true) (plam (i) (fill i Bool true [])))
(def q (path (i) Bool true true)
  (plam (i) (hcomp Bool true (wall (eq i 1) true []))))
(def r (path (i) Bool true true) (plam (i) (transp i Bool true)))")
    .expect("derived kan");
    assert_eq!(snapshot.normal(0).as_deref(), Some("(λdim true)"));
    assert_eq!(snapshot.normal(1).as_deref(), Some("(λdim true)"));
    assert_eq!(snapshot.normal(2).as_deref(), Some("(λdim true)"));
}

#[test]
fn a_wall_that_leaves_the_base_is_rejected() {
    // `hcomp Bool false [i=1 ↦ true]` would type `Path Bool false true`: on
    // `i = 1` the wall starts at `true`, not at the base (TY.18).
    let failure = run("(def q (path (i) Bool false true)
  (plam (i) (hcomp Bool false (wall (eq i 1) true []))))")
    .expect_err("wall disagrees with the base");
    assert_eq!(failure.rule(), "TY.18");
}
