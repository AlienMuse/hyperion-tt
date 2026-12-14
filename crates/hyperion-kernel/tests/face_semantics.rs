use hyperion_kernel::{Dim, Formula, Solver};

fn end(index: usize, value: bool) -> Formula {
    Formula::Endpoint(index, value)
}

fn and(a: Formula, b: Formula) -> Formula {
    Formula::And(Box::new(a), Box::new(b))
}

fn or(a: Formula, b: Formula) -> Formula {
    Formula::Or(Box::new(a), Box::new(b))
}

fn not(a: Formula) -> Formula {
    Formula::Not(Box::new(a))
}

/// Pointwise semantics of a cube-only formula.
fn eval(formula: &Formula, env: &[bool]) -> bool {
    match formula {
        Formula::Top => true,
        Formula::Bottom => false,
        Formula::Endpoint(index, value) => env[*index] == *value,
        Formula::Le(..) => panic!("order atoms are not cube formulas"),
        Formula::And(a, b) => eval(a, env) && eval(b, env),
        Formula::Or(a, b) => eval(a, env) || eval(b, env),
        Formula::Not(a) => !eval(a, env),
    }
}

fn cubic_formulas() -> Vec<Formula> {
    vec![
        Formula::Top,
        Formula::Bottom,
        end(0, false),
        end(0, true),
        end(1, false),
        and(end(0, false), end(0, true)),
        or(end(0, false), end(0, true)),
        and(end(0, false), end(1, true)),
        or(end(0, false), end(1, true)),
        not(end(0, false)),
        not(and(end(0, false), end(1, true))),
        not(or(end(0, false), end(1, true))),
        and(or(end(0, false), end(1, false)), end(2, true)),
        or(
            and(end(0, false), end(1, false)),
            and(end(0, true), end(1, true)),
        ),
        // Disjunctions where one side implies the other: absorption must keep
        // the more general branch.
        or(end(1, true), Formula::Top),
        or(Formula::Top, end(1, true)),
        or(end(0, false), and(end(0, false), end(1, true))),
        or(and(end(0, false), end(1, true)), end(0, false)),
        or(
            and(end(0, true), end(2, false)),
            or(end(2, false), end(1, true)),
        ),
    ]
}

fn assignments(vars: usize) -> Vec<Vec<bool>> {
    let mut out = Vec::new();
    for mask in 0..(1u32 << vars) {
        out.push((0..vars).map(|i| mask & (1 << i) != 0).collect());
    }
    out
}

#[test]
fn implication_matches_pointwise_semantics() {
    let formulas = cubic_formulas();
    let envs = assignments(3);
    let mut solver = Solver::new(10_000_000);
    for a in &formulas {
        let face_a = solver.compile(a, 3, 0).unwrap();
        for b in &formulas {
            let face_b = solver.compile(b, 3, 0).unwrap();
            let semantic = envs.iter().all(|env| !eval(a, env) || eval(b, env));
            let solved = solver.implies(&face_a, &face_b).unwrap();
            // Soundness only: the solver may be stronger than Boolean-point
            // semantics, because a face constrains the generic point as well.
            assert!(
                !solved || semantic,
                "unsound implication for {a:?} => {b:?}"
            );
        }
    }
}

fn point(env: &[bool]) -> Formula {
    let mut formula = Formula::Top;
    for (index, value) in env.iter().enumerate() {
        formula = and(formula, end(index, *value));
    }
    formula
}

#[test]
fn point_satisfaction_agrees_with_compiled_faces() {
    let formulas = cubic_formulas();
    let envs = assignments(3);
    let mut solver = Solver::new(10_000_000);
    for formula in &formulas {
        let face = solver.compile(formula, 3, 0).unwrap();
        for env in &envs {
            let point_face = solver.compile(&point(env), 3, 0).unwrap();
            let reached = solver.implies(&point_face, &face).unwrap();
            assert_eq!(
                reached,
                eval(formula, env),
                "point mismatch for {formula:?} at {env:?}"
            );
        }
    }
}

#[test]
fn forall_matches_pointwise_universal_quantification() {
    let formulas = cubic_formulas();
    let envs = assignments(3);
    let mut solver = Solver::new(10_000_000);
    for formula in &formulas {
        let face = solver.compile(formula, 3, 0).unwrap();
        for index in 0..3 {
            let forall = face.forall_cube(index).unwrap();
            for env in &envs {
                let mut at_zero = env.clone();
                at_zero[index] = false;
                let mut at_one = env.clone();
                at_one[index] = true;
                let expected = eval(formula, &at_zero) && eval(formula, &at_one);
                let point_face = solver.compile(&point(env), 3, 0).unwrap();
                let reached = solver.implies(&point_face, &forall).unwrap();
                // Soundness only: forall ranges over generic extensions too.
                assert!(
                    !reached || expected,
                    "unsound forall for {formula:?}, index {index}, env {env:?}"
                );
            }
        }
    }
}

#[test]
fn substitution_matches_pointwise_semantics() {
    // `φ(i/e)` at a point is `φ` at the same point with `i` set to `e`; the
    // substitution re-normalises by absorption, which must keep the more
    // general branch.
    let formulas = cubic_formulas();
    let envs = assignments(3);
    let mut solver = Solver::new(10_000_000);
    for formula in &formulas {
        let face = solver.compile(formula, 3, 0).unwrap();
        for index in 0..3 {
            for end in [false, true] {
                let substituted = face.subst(index, end);
                for env in &envs {
                    let mut fixed = env.clone();
                    fixed[index] = end;
                    let point_face = solver.compile(&point(env), 3, 0).unwrap();
                    let reached = solver.implies(&point_face, &substituted).unwrap();
                    assert_eq!(
                        reached,
                        eval(formula, &fixed),
                        "substitution mismatch for {formula:?}, index {index} := {end}, env {env:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn dimension_algebra_laws() {
    let i = Dim::var(0);
    let j = Dim::var(1);
    let k = Dim::var(2);
    let not = |d: &Dim| d.neg();

    // distributivity
    assert_eq!(i.meet(&j.join(&k)), i.meet(&j).join(&i.meet(&k)));
    // absorption
    assert_eq!(i.join(&i.meet(&j)), i);
    assert_eq!(i.meet(&i.join(&j)), i);
    // De Morgan
    assert_eq!(i.meet(&j).neg(), not(&i).join(&not(&j)));
    assert_eq!(i.join(&j).neg(), not(&i).meet(&not(&j)));
    // substitution commutes with meet
    let mixed = i.join(&j).meet(&k);
    assert_eq!(
        mixed.subst(1, true),
        i.join(&Dim::one()).meet(&k).subst(1, true)
    );
    assert_eq!(
        i.join(&j).meet(&k).subst(0, false),
        j.meet(&k).subst(0, false)
    );
}
