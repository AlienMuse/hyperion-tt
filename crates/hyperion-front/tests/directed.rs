use hyperion_front::compile;
use hyperion_kernel::{Kind, Limits, Snapshot, replay};

fn run(text: &str) -> Result<Snapshot, hyperion_kernel::Failure> {
    let bytes = compile(text).expect("elaboration");
    replay(&bytes, &Limits::default())
}

#[test]
fn two_elimination_computes() {
    let snapshot = run(
        "(def f (pi (x Two) Two) (lam (x) (two-elim (y) Two two1 two0 x)))
         (def a Two (app f two0))
         (def b Two (app f two1))",
    )
    .expect("two-elim");
    assert_eq!(snapshot.normal(1).as_deref(), Some("1₂"));
    assert_eq!(snapshot.normal(2).as_deref(), Some("0₂"));
}

#[test]
fn order_arrow_is_non_invertible() {
    let snapshot = run("(axiom le-01 (le two0 two1))
         (axiom le-strict (pi (p (le two1 two0)) Empty))
         (def forward (le two0 two1) le-01)
         (def no-inverse (pi (g (le two1 two0)) Empty) (lam (g) (app le-strict g)))")
    .expect("C01");
    assert_eq!(snapshot.len(), 4);
    assert_eq!(snapshot.normal(3).as_deref(), Some("(λ (g1 #0))"));
}

#[test]
fn empty_elimination_is_available() {
    let snapshot = run("(axiom le-strict (pi (p (le two1 two0)) Empty))
         (axiom empty-elim (pi (A (U 0)) (pi (e Empty) A)))
         (def boom (pi (g (le two1 two0)) (le two0 two1))
           (lam (g) (empty-elim (le two0 two1) (app le-strict g))))")
    .expect("empty-elim");
    assert_eq!(snapshot.len(), 3);
}

#[test]
fn directed_arrow_endpoints() {
    let snapshot = run("(def arrow (hom Two two0 two1) (hom-lam (i) (vertex i)))
         (def at0 Two (hom-app arrow d0))
         (def at1 Two (hom-app arrow d1))")
    .expect("hom arrow");
    assert_eq!(snapshot.normal(1).as_deref(), Some("0₂"));
    assert_eq!(snapshot.normal(2).as_deref(), Some("1₂"));
}

#[test]
fn hom_endpoint_mismatch_is_rejected() {
    let failure =
        run("(def bad (hom Two two0 two1) (hom-lam (i) two0))").expect_err("endpoint mismatch");
    assert_eq!(failure.rule(), "TY.24");
}

#[test]
fn hom_application_of_non_hom_is_rejected() {
    let failure = run("(def bad Two (hom-app two0 d0))").expect_err("not a hom");
    assert_eq!(failure.rule(), "TY.22");
    assert_eq!(failure.kind(), Kind::IllTyped);
}

#[test]
fn regime_separation_is_enforced() {
    let failure = run("(def bad (hom (U 0) Bool Bool)
           (hom-lam (i) (path (j) (U 0) Bool Bool)))")
    .expect_err("mixed intervals");
    assert_eq!(failure.rule(), "SC.0");
}

#[test]
fn proof_irrelevance_makes_order_proofs_equal() {
    // Two distinct opaque proofs of the same order atom are convertible.
    let snapshot = run("(axiom le-01 (le two0 two1))
         (axiom le-other (le two0 two1))
         (def same (pi (p (le two0 two1)) (le two0 two1)) (lam (p) le-01))")
    .expect("proof irrelevance");
    assert_eq!(snapshot.len(), 3);
}

#[test]
fn ext_formation_and_endpoints() {
    // The one-dimensional extension over `Two` with no boundary; the arrow
    // `λi. vertex i` computes its endpoints.
    let snapshot = run("(def line (U 0) (ext (i) (tope-top) Two []))
         (def arrow (ext (i) (tope-top) Two []) (ext-lam (i) (vertex i)))
         (def at0 Two (ext-app arrow d0))
         (def at1 Two (ext-app arrow d1))")
    .expect("ext arrow");
    assert_eq!(snapshot.normal(2).as_deref(), Some("0₂"));
    assert_eq!(snapshot.normal(3).as_deref(), Some("1₂"));
}

#[test]
fn ext_boundary_is_checked_on_its_face_only() {
    // The body is `vertex i`, which is `0₂` on `i = 0` and `1₂` elsewhere. A
    // wall demanding `0₂` at `i = 0` is met; the values off the face are
    // unconstrained, which is the meaning of a partial element.
    let snapshot = run(
        "(def bounded (ext (i) (tope-top) Two (wall (tope-le i d0) two0 []))
           (ext-lam (i) (vertex i)))",
    )
    .expect("boundary on its face");
    assert_eq!(snapshot.len(), 1);
}

#[test]
fn ext_wrong_boundary_is_rejected() {
    let failure = run(
        "(def bad (ext (i) (tope-top) Two (wall (tope-le i d0) two1 []))
               (ext-lam (i) (vertex i)))",
    )
    .expect_err("wrong boundary");
    assert_eq!(failure.rule(), "EX.4");
    assert_eq!(failure.kind(), Kind::IllTyped);
}

#[test]
fn ext_rejects_negation() {
    let failure = run("(def bad (U 0) (ext (i) (dnot i) Bool []))").expect_err("negation");
    assert_eq!(failure.rule(), "SC.0");
}

#[test]
fn ext_rejects_arity_above_three() {
    let failure =
        run("(def bad (U 0) (ext (i j k l) (tope-top) Bool []))").expect_err("arity four");
    assert_eq!(failure.rule(), "EX.8");
    assert_eq!(failure.kind(), Kind::ResourceLimit);
}

#[test]
fn hom_is_an_extension_type() {
    // A `hom` and the corresponding one-dimensional extension type are
    // convertible, so an identity between them type-checks.
    let snapshot = run("(def swap (pi (f (hom Two two0 two1))
               (ext (i) (tope-or (tope-le i d0) (tope-le d1 i)) Two (wall (tope-le i d0) two0 (wall (tope-le d1 i) two1 []))))
           (lam (f) f))")
    .expect("hom is ext");
    assert_eq!(snapshot.len(), 1);
}

#[test]
fn ext_shape_of_the_simplex_is_well_formed() {
    // Δ² and its boundary ∂Δ² as extension types.
    let snapshot = run("(def triangle (U 0) (ext (i j) (tope-top) Two []))
         (def boundary (U 0)
           (ext (i j)
             (tope-or (tope-le j d0)
               (tope-or (tope-and (tope-le j i) (tope-le i j))
                 (tope-and (tope-le d1 j) (tope-le j i))))
             Two
             (wall (tope-le j d0) two0
               (wall (tope-and (tope-le j i) (tope-le i j)) two1
                 (wall (tope-and (tope-le d1 j) (tope-le j i)) two1 [])))))")
    .expect("simplex shapes");
    assert_eq!(snapshot.len(), 2);
}

const LIBRARY: &str = include_str!("../../../examples/directed.ht");

fn find(snapshot: &Snapshot, name: &str) -> usize {
    (0..snapshot.len())
        .find(|index| snapshot.name(*index) == Some(name))
        .unwrap_or_else(|| panic!("missing declaration {name}"))
}

#[test]
fn directed_library_cold_replay() {
    let snapshot = run(LIBRARY).expect("directed library");
    for name in [
        "is-contr",
        "hom2",
        "is-segal",
        "compose",
        "degenerate",
        "idarr",
        "comp-unit-left",
        "degenerate-right",
        "comp-unit-right",
        "hom-strict",
        "arrow-not-invertible",
        "is-equiv",
        "is-discrete",
        "two-path",
        "two-not-discrete",
        "is-rezk",
        "segal-associativity",
    ] {
        find(&snapshot, name);
    }
}

#[test]
fn segal_composition_and_unit() {
    // Both unit laws are proved, not obligations.
    let snapshot = run(LIBRARY).expect("directed library");
    for name in ["comp-unit-left", "comp-unit-right"] {
        let index = find(&snapshot, name);
        assert_eq!(snapshot.is_opaque(index), Some(false), "{name} is opaque");
    }
}

#[test]
fn segal_associativity_is_a_named_obligation() {
    let snapshot = run(LIBRARY).expect("directed library");
    let index = find(&snapshot, "segal-associativity");
    assert_eq!(snapshot.is_opaque(index), Some(true));
}

#[test]
fn two_is_not_discrete() {
    // Conditional on the disclosed shape axiom `hom-strict` (C01); the proof
    // itself is derived, not assumed.
    let snapshot = run(LIBRARY).expect("directed library");
    let index = find(&snapshot, "two-not-discrete");
    assert_eq!(snapshot.is_opaque(index), Some(false));
}

#[test]
fn arrow_is_not_invertible() {
    let snapshot = run(LIBRARY).expect("directed library");
    let index = find(&snapshot, "arrow-not-invertible");
    assert_eq!(snapshot.is_opaque(index), Some(false));
}

#[test]
fn rec_or_rejects_a_partial_split() {
    // `(i <= 0) or (1 <= i)` fails at an interior point: no total branch.
    let error = run("(def bad (path (i) Bool true false)
           (plam (i) (rec-or (tope-le i d0) (tope-le d1 i) true false)))")
    .expect_err("partial split");
    assert!(format!("{error}").contains("holds everywhere"), "{error}");
}

#[test]
fn rec_or_rejects_disagreeing_branches() {
    // The split `(i <= 0) or (0 <= i)` holds everywhere, but the two branches
    // must agree where both topes hold, i.e. at `i = 0`.
    let error = run(
        "(def bad (ext (i) (tope-top) Bool (wall (tope-top) true []))
           (ext-lam (i) (rec-or (tope-le i d0) (tope-le d0 i) true false)))",
    )
    .expect_err("disagreement");
    assert!(format!("{error}").contains("disagree"), "{error}");
}

#[test]
fn connection_square_computes_through_the_second_branch() {
    // connmax f at (t, s) = (1, 0) takes the `s <= t` branch and yields f(1).
    let snapshot = run(
        "(axiom A (U 0)) (axiom x A) (axiom y A) (axiom f (hom A x y))
         (def square (ext (t s) (tope-or (tope-le t d0)
             (tope-or (tope-le s d0)
               (tope-or (tope-le d1 t) (tope-le d1 s)))) A
             (wall (tope-le t d0) (ext-app f s)
               (wall (tope-le s d0) (ext-app f t)
                 (wall (tope-le d1 t) (ext-app f d1)
                   (wall (tope-le d1 s) (ext-app f d1) [])))))
           (ext-lam (t s)
             (rec-or (tope-le t s) (tope-le s t) (ext-app f s) (ext-app f t))))
         (def corner (path (k) A (ext-app f d1) (ext-app f d1))
           (plam (k) (ext-app square d1 d0)))",
    )
    .expect("connection square");
    assert_eq!(snapshot.len(), 6);
    let corner = snapshot.normal(5).expect("corner normal form");
    assert!(!corner.contains("rec-or"), "{corner}");
}

#[test]
fn path_concatenation_uses_pointwise_extension_composition() {
    // Path concatenation in an abstract type: the composition `comp` has to
    // reduce in the (constant) extension family (KN.9).
    let snapshot = run("(def concat
           (pi (A (U 0)) (pi (x A) (pi (y A) (pi (z A)
             (pi (p (path (k) A x y)) (pi (q (path (k) A y z))
               (path (k) A x z)))))))
           (lam (A) (lam (x) (lam (y) (lam (z) (lam (p) (lam (q)
             (plam (k)
               (comp (i) A (papp p k)
                 (wall (eq k 0) x
                   (wall (eq k 1) (papp q i) [])))))))))))")
    .expect("path concatenation");
    assert_eq!(snapshot.len(), 1);
}

#[test]
fn tope_contexts_are_assumed_only_inside_walls() {
    // A wall term is only used on its face, so the face's tope may be assumed
    // while checking it; the same split in a body must still hold everywhere.
    let source = "(axiom A (U 0)) (axiom a A) (axiom b A)
         (def ok (ext (i) (tope-le i d0) A
             (wall (tope-le i d0) (rec-or (tope-le i d0) (tope-le d1 i) a b) []))
           (ext-lam (i) a))";
    let snapshot = run(source).expect("wall-scoped split");
    assert_eq!(snapshot.len(), 4);

    let bad = "(axiom A (U 0)) (axiom a A) (axiom b A)
         (def bad (ext (i) (tope-le i d0) A (wall (tope-le i d0) a []))
           (ext-lam (i) (rec-or (tope-le i d0) (tope-le d1 i) a b)))";
    let error = run(bad).expect_err("body split");
    assert!(format!("{error}").contains("holds everywhere"), "{error}");
}

#[test]
fn arrows_are_not_elements_of_the_function_type_over_two() {
    // The paper's associativity proof applies Segal to A^two and needs the
    // arrows themselves as objects of that type. In this kernel an arrow is an
    // `Ext` element, and an `Ext` element is not an element of `Pi (s : Two) A`:
    // this is the kernel-checked obstruction recorded in DIRECTED.md section 5.
    let error = run("(axiom A (U 0)) (axiom w A) (axiom x A)
         (axiom f (hom A w x)) (axiom h (hom A w x))
         (def alpha (hom (pi (s Two) A) f h) (ext-lam (i) (lam (s) w)))")
    .expect_err("arrow is not a function over Two");
    assert!(format!("{error}").contains("type mismatch"), "{error}");
}
