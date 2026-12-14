use hyperion_kernel::{Dim, Formula, Kind, Solver};

fn end(index: usize, value: bool) -> Formula {
    Formula::Endpoint(index, value)
}

fn and(a: Formula, b: Formula) -> Formula {
    Formula::And(Box::new(a), Box::new(b))
}

fn or(a: Formula, b: Formula) -> Formula {
    Formula::Or(Box::new(a), Box::new(b))
}

#[test]
fn dimension_is_a_free_de_morgan_algebra() {
    let i = Dim::var(0);
    let not_i = Dim::neg_var(0);
    assert!(!i.meet(&not_i).is_zero(), "i & ~i must not collapse to 0");
    assert!(!i.join(&not_i).is_one(), "i | ~i must not collapse to 1");
    assert_eq!(i.neg().neg(), i, "double negation");
    assert_eq!(Dim::one().meet(&i), i);
    assert_eq!(Dim::zero().join(&i), i);
}

#[test]
fn dimension_substitution() {
    let i = Dim::var(0);
    assert!(i.subst(0, true).is_one());
    assert!(i.subst(0, false).is_zero());
    let mixed = i.meet(&Dim::var(1));
    let evaluated = mixed.subst(0, false);
    assert!(evaluated.is_zero());
    let evaluated = mixed.subst(0, true);
    assert!(!evaluated.is_zero());
}

#[test]
fn face_implication_and_forall() {
    let mut solver = Solver::new(1_000_000);
    let zero = solver.compile(&end(0, false), 1, 0).unwrap();
    let both = solver
        .compile(&or(end(0, false), end(0, true)), 1, 0)
        .unwrap();
    assert!(solver.implies(&zero, &both).unwrap());
    assert!(!solver.implies(&both, &zero).unwrap());
    assert!(both.forall_cube(0).unwrap().is_bottom());
}

#[test]
fn contradictory_cube_branch_is_empty() {
    let mut solver = Solver::new(1_000_000);
    let contradiction = solver
        .compile(&and(end(0, false), end(0, true)), 1, 0)
        .unwrap();
    assert!(contradiction.is_bottom());
}

#[test]
fn forall_keeps_independent_branches() {
    let mut solver = Solver::new(1_000_000);
    let formula = or(end(0, false), end(1, true));
    let face = solver.compile(&formula, 2, 0).unwrap();
    let remained = face.forall_cube(0).unwrap();
    assert!(!remained.is_bottom());
    let only_j = solver.compile(&end(1, true), 2, 0).unwrap();
    assert!(solver.implies(&remained, &only_j).unwrap());
    assert!(solver.implies(&only_j, &remained).unwrap());
}

#[test]
fn order_atoms() {
    let mut solver = Solver::new(1_000_000);
    let le23 = solver.compile(&Formula::Le(2, 3), 0, 2).unwrap();
    let le32 = solver.compile(&Formula::Le(3, 2), 0, 2).unwrap();
    assert!(solver.implies(&le23, &le23).unwrap());
    assert!(!solver.implies(&le23, &le32).unwrap());
    let both = solver
        .compile(&and(Formula::Le(2, 3), Formula::Le(3, 2)), 0, 2)
        .unwrap();
    assert!(solver.implies(&both, &le32).unwrap());
}

#[test]
fn endpoints_are_strictly_ordered() {
    let mut solver = Solver::new(1_000_000);
    let bottom_to_top = solver.compile(&Formula::Le(0, 1), 0, 0).unwrap();
    let top_to_bottom = solver.compile(&Formula::Le(1, 0), 0, 0).unwrap();
    assert!(!bottom_to_top.is_bottom());
    assert!(top_to_bottom.is_bottom());
}

#[test]
fn directed_shapes_are_positive() {
    let mut solver = Solver::new(1_000_000);
    let negated = Formula::Not(Box::new(Formula::Le(2, 3)));
    let failure = solver
        .compile(&negated, 0, 2)
        .expect_err("no negation in shapes");
    assert_eq!(failure.kind(), Kind::IllScoped);
}

#[test]
fn top_and_bottom() {
    let mut solver = Solver::new(1_000_000);
    let top = solver.compile(&Formula::Top, 0, 0).unwrap();
    let bottom = solver.compile(&Formula::Bottom, 0, 0).unwrap();
    assert!(solver.implies(&bottom, &top).unwrap());
    assert!(!solver.implies(&top, &bottom).unwrap());
}

#[test]
fn order_coordinate_limit() {
    let mut solver = Solver::new(1_000_000);
    let failure = solver
        .compile(&Formula::Top, 0, 63)
        .expect_err("too many coordinates");
    assert_eq!(failure.rule(), "FO.7");
}

#[test]
fn face_budget_is_enforced() {
    let mut solver = Solver::new(0);
    let failure = solver.compile(&Formula::Top, 0, 0).expect_err("no budget");
    assert_eq!(failure.rule(), "RS.7");
}

#[test]
fn face_branch_limit() {
    let mut formula = Formula::Top;
    for index in 0..11 {
        formula = and(formula, or(end(index, false), end(index, true)));
    }
    let mut solver = Solver::new(10_000_000);
    let failure = solver
        .compile(&formula, 11, 0)
        .expect_err("branch explosion");
    assert_eq!(failure.rule(), "RS.6");
}

#[test]
fn a_face_is_its_branches_whatever_the_context_width() {
    // FC.11: the same cofibration compiled under one and under three cube
    // variables — a glue face inside a square against the same face on its
    // boundary line — is one face.
    let mut solver = Solver::new(1_000_000);
    let narrow = solver.compile(&end(0, false), 1, 0).unwrap();
    let wide = solver.compile(&end(0, false), 3, 0).unwrap();
    assert_eq!(narrow, wide);
    let other = solver.compile(&end(0, true), 3, 0).unwrap();
    assert_ne!(narrow, other);
}
