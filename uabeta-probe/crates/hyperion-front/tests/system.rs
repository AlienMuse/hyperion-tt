//! The side conditions of a composite `comp^i A [φₖ ↦ uₖ] a0` (CCHM §4.1):
//! faces without `i` (TY.25), walls that start at the base (TY.18), and walls
//! that agree where their faces overlap (GL.4). Each rejection below was an
//! accepted proof of `true ≡ false` (or of a boundary chosen by wall order)
//! before the checker enforced the condition.

use hyperion_front::compile;
use hyperion_kernel::{Failure, Limits, Snapshot, replay};

fn run(source: &str) -> Result<Snapshot, Failure> {
    let bytes = compile(source).expect("elaboration");
    replay(&bytes, &Limits::default())
}

fn rule(source: &str) -> String {
    run(source).expect_err("rejected").rule().to_owned()
}

const LOOPS: &str = "
(axiom A (U 0))
(axiom a A)
(axiom p (path (i) A a a))
(axiom q (path (i) A a a))";

#[test]
fn a_face_on_the_composition_dimension_is_rejected() {
    // Read at `i = 1`, the faces pick `true` at `j = 0` and `false` at `j = 1`.
    let source = "(def bad (path (j) Bool true false)
      (plam (j) (comp (i) Bool true
        (wall (and (eq i 1) (eq j 0)) true
        (wall (and (eq i 1) (eq j 1)) false [])))))";
    assert_eq!(rule(source), "TY.25");
    // `(i = 0) ∨ (i = 1)` is not the whole cube in the face lattice.
    let source = "(def c Bool (comp (i) Bool true (wall (or (eq i 0) (eq i 1)) true [])))";
    assert_eq!(rule(source), "TY.25");
}

#[test]
fn a_redundant_mention_of_the_composition_dimension_is_accepted() {
    // `(j = 0) ∨ ((j = 0) ∧ (i = 1))` is the face `j = 0`. Off it the
    // composite is a plain transport, which CCHM does not reduce in a neutral
    // type.
    let source = format!(
        "{LOOPS}
         (def c (path (j) A a (hcomp A a []))
           (plam (j) (comp (i) A a
             (wall (or (eq j 0) (and (eq j 0) (eq i 1))) (papp p i) []))))"
    );
    assert_eq!(run(&source).expect("independent face").len(), 5);
}

#[test]
fn a_wall_that_leaves_the_base_is_rejected() {
    // The `j = 1` wall starts at `false`, the base is `true`.
    let source = "(def bad (path (j) Bool true false)
      (plam (j) (comp (i) Bool true
        (wall (eq j 0) true
        (wall (eq j 1) false [])))))";
    assert_eq!(rule(source), "TY.18");
}

#[test]
fn overlapping_walls_must_agree() {
    // Both walls start at the base, but `p` and `q` are different loops.
    let source = format!(
        "{LOOPS}
         (def clash A (comp (i) A a (wall (top) (papp p i) (wall (top) (papp q i) []))))"
    );
    assert_eq!(rule(&source), "GL.4");
    // On the overlap `j = 0` the two walls are the same loop.
    let source = format!(
        "{LOOPS}
         (def agree (path (j) A a a)
           (plam (j) (comp (i) A a
             (wall (eq j 0) (papp p i) (wall (top) (papp p i) [])))))"
    );
    assert_eq!(run(&source).expect("compatible system").len(), 5);
}

#[test]
fn universe_walls_that_disagree_on_their_overlap_are_rejected() {
    // Before GL.4 the boundary at `j = 0` was whichever wall came first.
    let source = "(def clash
      (pi (A (U 0)) (pi (P (path (i) (U 0) A Bool)) (pi (Q (path (i) (U 0) A Nat)) (U 0))))
      (lam (A) (lam (P) (lam (Q)
        (comp (i) (U 0) A (wall (top) (papp P i) (wall (top) (papp Q i) [])))))))";
    assert_eq!(rule(source), "GL.4");
}

#[test]
fn a_restricted_stuck_composite_computes() {
    // The base is stuck in the neutral line `P`; restricted to `j = 0` its
    // wall becomes the whole cube and it computes to the transport (CV.16),
    // which is what the outer wall starts at.
    let source = "
(axiom A (U 0))
(axiom B (U 0))
(axiom P (path (i) (U 0) A B))
(axiom x A)
(def tr B (comp (i) (papp P i) x []))
(def c (path (j) B tr (hcomp B tr []))
  (plam (j) (hcomp B (comp (i) (papp P i) x (wall (eq j 0) (fill i (papp P i) x []) []))
    (wall (eq j 0) tr []))))";
    assert_eq!(run(source).expect("restricted composite").len(), 6);
}
