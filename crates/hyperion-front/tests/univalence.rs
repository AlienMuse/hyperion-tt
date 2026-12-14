use hyperion_front::compile;
use hyperion_kernel::{Limits, Snapshot, replay};

fn run(text: &str) -> Result<Snapshot, hyperion_kernel::Failure> {
    let bytes = compile(text).expect("elaboration");
    replay(&bytes, &Limits::default())
}

const IDENTITY_FOUR: &str = "
(def e4
  (sigma (f (pi (x Bool) Bool))
    (sigma (g (pi (y Bool) Bool))
      (sigma (eta (pi (t Bool) (path (i) Bool (app g (app f t)) t)))
        (pi (a Bool) (path (i) Bool (app f (app g a)) a)))))
  (pair (lam (x) x)
    (pair (lam (y) y)
      (pair (lam (t) (plam (i) t))
            (lam (a) (plam (i) a))))))";

#[test]
fn four_field_identity_equivalence_is_accepted() {
    let snapshot = run(&format!(
        "{IDENTITY_FOUR}
         (def t (glue-type (top) Bool Bool e4) true)"
    ))
    .expect("four-field glue");
    assert_eq!(snapshot.normal(1).as_deref(), Some("true"));
}

#[test]
fn four_field_equivalence_with_a_wrong_homotopy_is_rejected() {
    let failure = run("
(def bad
  (sigma (f (pi (x Bool) Bool))
    (sigma (g (pi (y Bool) Bool))
      (sigma (eta (pi (t Bool) (path (i) Bool (app g (app f t)) t)))
        (pi (a Bool) (path (i) Bool (app f (app g a)) a)))))
  (pair (lam (x) x)
    (pair (lam (y) y)
      (pair (lam (t) (plam (i) true))
            (lam (a) (plam (i) a))))))
(def t (glue-type (top) Bool Bool bad) true)")
    .expect_err("wrong homotopy");
    assert!(failure.kind() == hyperion_kernel::Kind::IllTyped);
}

#[test]
fn glue_side_condition_is_checked_only_on_the_face() {
    // The partial element `vertex i` agrees with the base `vertex 1` only on
    // the face `i = 1`; restricting the side condition to the face accepts it.
    let snapshot = run("
(def e (sigma (f (pi (x Two) Two)) (pi (y Two) Two))
  (pair (lam (x) x) (lam (y) y)))
(def p (path (i) Two (vertex d1) (vertex d1))
  (plam (i)
    (unglue (ann (glue (eq i 1) (vertex i) (vertex d1))
                  (glue-type (eq i 1) Two Two e)))))")
    .expect("face-restricted side condition");
    assert_eq!(snapshot.len(), 2);
    assert_eq!(snapshot.normal(1).as_deref(), Some("(λdim 1₂)"));
}

const NOT_EQUIV: &str = "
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
fn ua_has_computing_endpoints() {
    run(&format!(
        "{NOT_EQUIV}
         (def at0 (pi (x (papp uan d0)) Bool) (lam (x) x))
         (def at1 (pi (x Bool) (papp uan d1)) (lam (x) x))"
    ))
    .expect("ua endpoints are definitionally the source and target types");
}

#[test]
fn transport_along_ua_not_computes() {
    let snapshot = run(&format!(
        "{NOT_EQUIV}
         (def trt Bool (comp (i) (papp uan i) true []))
         (def trf Bool (comp (i) (papp uan i) false []))"
    ))
    .expect("transport along ua");
    assert_eq!(snapshot.normal(4).as_deref(), Some("false"));
    assert_eq!(snapshot.normal(5).as_deref(), Some("true"));
}

#[test]
fn universe_loop_is_distinguishable_from_reflexivity() {
    let snapshot = run(&format!(
        "{NOT_EQUIV}
         (def refl-loop (path (i) (U 0) Bool Bool) (plam (i) Bool))
         (def loop Bool (comp (i) (papp uan i) true []))
         (def id Bool (comp (i) (papp refl-loop i) true []))"
    ))
    .expect("transport observations");
    assert_eq!(snapshot.normal(5).as_deref(), Some("false"));
    assert_eq!(snapshot.normal(6).as_deref(), Some("true"));
}

#[test]
fn universe_loop_is_not_convertible_to_reflexivity() {
    let failure = run(&format!(
        "{NOT_EQUIV}
         (def refl-loop (path (i) (U 0) Bool Bool) (plam (i) Bool))
         (def bad
           (pi (h (path (j) (path (i) (U 0) Bool Bool) uan uan))
               (path (j) (path (i) (U 0) Bool Bool) uan refl-loop))
           (lam (h) h))"
    ))
    .expect_err("ua not is not the identity loop");
    assert_eq!(failure.rule(), "CV.2");
}

#[test]
fn transport_along_ua_with_a_complex_base_type() {
    // The base type is a path type, not a ground type; the Glue composition
    // rule uses the recorded shape of the base, so transport still computes.
    let snapshot = run("
(def P (U 0) (path (i) Bool true true))
(def e4
  (sigma (f (pi (x P) P))
    (sigma (g (pi (y P) P))
      (sigma (eta (pi (t P) (path (j) P (app g (app f t)) t)))
        (pi (a P) (path (j) P (app f (app g a)) a)))))
  (pair (lam (x) x)
    (pair (lam (y) y)
      (pair (lam (t) (plam (j) t))
            (lam (a) (plam (j) a))))))
(def uaP (path (i) (U 0) P P)
  (plam (i) (glue-type (eq i 0) P P e4)))
(def a P (plam (i) true))
(def moved P (comp (i) (papp uaP i) a []))")
    .expect("transport over a path type");
    assert_eq!(snapshot.normal(4).as_deref(), Some("(λdim true)"));
}

#[test]
fn universe_composition_is_a_type() {
    // Composition in the universe with no walls is the base type: the
    // generated glue has the empty face, so it is definitionally the base.
    let snapshot = run(&format!(
        "{NOT_EQUIV}
         (def U2 (U 0) (comp (i) (U 0) Bool []))
         (def y U2 false)"
    ))
    .expect("universe composition");
    assert_eq!(snapshot.normal(5).as_deref(), Some("false"));
}

#[test]
fn composition_walls_are_checked_on_their_face() {
    // `true` inhabits `uan (i ∧ j)` only where `j = 0`; the wall is checked
    // against the family restricted to its face, not in the whole context.
    let snapshot = run(&format!(
        "{NOT_EQUIV}
         (def t (path (j) (papp uan j) true false)
           (plam (j) (comp (i) (papp uan (dand i j)) true (wall (eq j 0) true []))))"
    ))
    .expect("face-restricted wall");
    assert_eq!(snapshot.len(), 5);
}
