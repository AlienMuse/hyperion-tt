//! Shape types over the interval type `Two` (option A of the associativity plan).

use hyperion_front::compile;
use hyperion_kernel::{Limits, Snapshot, replay};

fn run(text: &str) -> Result<Snapshot, hyperion_kernel::Failure> {
    let bytes = compile(text).expect("elaboration");
    replay(&bytes, &Limits::default())
}

const BASE: &str = "(axiom A (U 0)) (axiom w A) (axiom x A)
    (axiom f (pi (s Two) A))
    (def left-end (text (t) (tope-le t two0) A (wall (tope-le t two0) w []))
      (text-lam (t) w))";

#[test]
fn shape_application_computes_on_a_wall() {
    let snapshot = run(&format!("{BASE} (def at-zero A (text-app left-end two0))"))
        .expect("shape application");
    // The endpoint is decided and the wall term is the value.
    assert_eq!(snapshot.normal(5).as_deref(), Some("g1"));
}

#[test]
fn the_forgetful_map_to_the_function_type_is_definitional() {
    // `lam t. h t` is an ordinary function; aplicando-la is beta for Pi.
    let snapshot = run(&format!(
        "{BASE}
         (def forget (pi (s Two) A) (lam (s) (text-app left-end s)))
         (def applied A (app forget two0))"
    ))
    .expect("forgetful map");
    assert_eq!(snapshot.normal(6).as_deref(), Some("g1"));
}

#[test]
fn shape_eta_makes_abstractions_equal_to_their_application() {
    // Two shape elements are compared pointwise (eta), so the undecorated
    // abstraction is accepted against the type it inhabits.
    run(&format!(
        "{BASE}
         (def again (text (t) (tope-le t two0) A (wall (tope-le t two0) w []))
           (text-lam (t) (text-app left-end t)))"
    ))
    .expect("shape eta");
}

#[test]
fn a_wall_outside_the_shape_is_rejected() {
    let error = run("(axiom A (U 0)) (axiom w A) (axiom x A)
         (def bad (text (t) (tope-le t two0) A (wall (tope-le two1 t) w []))
           (text-lam (t) w))")
    .expect_err("wall outside the shape");
    assert!(format!("{error}").contains("outside the shape"), "{error}");
}

#[test]
fn a_shape_argument_must_be_an_element_of_two() {
    let error = run("(axiom A (U 0)) (axiom w A)
         (def h (text (t) (tope-top) A (wall (tope-top) w [])) (text-lam (t) w))
         (def bad A (text-app h w))")
    .expect_err("argument not of Two");
    assert!(format!("{error}").contains("element of Two"), "{error}");
}

#[test]
fn a_shape_tope_may_only_name_its_own_variables() {
    // `u` is an outer variable of type `Two`, not a variable of the shape.
    let error = run("(axiom A (U 0)) (axiom w A)
         (def bad (pi (u Two) (U 0))
           (lam (u)
             (text (t) (tope-le u t) A (wall (tope-le u t) w [])
               (text-lam (t) w))))")
    .expect_err("tope outside the shape");
    assert!(
        format!("{error}").contains("outside the shape variables"),
        "{error}"
    );
}

#[test]
fn shape_application_arity_is_checked() {
    let error = run("(axiom A (U 0)) (axiom w A)
         (def h (text (t) (tope-top) A (wall (tope-top) w [])) (text-lam (t) w))
         (def bad A (text-app h))")
    .expect_err("arity");
    assert!(format!("{error}").contains("arity"), "{error}");
}
