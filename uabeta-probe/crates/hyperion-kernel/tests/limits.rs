mod common;

use common::{Builder, run};
use hyperion_kernel::{Kind, Limits, replay};

fn limits() -> Limits {
    Limits::default()
}

#[test]
fn unsupported_format_version() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    b.decl("t", bool_ty, true_);
    let mut bytes = b.bytes();
    bytes[4..6].copy_from_slice(&2u16.to_le_bytes());
    let failure = replay(&bytes, &limits()).expect_err("bad version");
    assert_eq!(failure.rule(), "FMT.2");
}

#[test]
fn node_limit_is_enforced() {
    let mut b = Builder::new();
    b.node(1, &[]);
    let tiny = Limits {
        nodes: 0,
        ..limits()
    };
    let failure = replay(&b.bytes(), &tiny).expect_err("node limit");
    assert_eq!(failure.rule(), "RS.2");
}

#[test]
fn declaration_limit_is_enforced() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    b.decl("t", bool_ty, true_);
    let tiny = Limits {
        declarations: 0,
        ..limits()
    };
    let failure = replay(&b.bytes(), &tiny).expect_err("declaration limit");
    assert_eq!(failure.rule(), "RS.3");
}

#[test]
fn byte_limit_is_enforced() {
    let mut b = Builder::new();
    b.node(1, &[]);
    let tiny = Limits {
        bytes: 1,
        ..limits()
    };
    let failure = replay(&b.bytes(), &tiny).expect_err("byte limit");
    assert_eq!(failure.rule(), "RS.4");
}

#[test]
fn step_limit_is_enforced() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    b.decl("t", bool_ty, true_);
    let tiny = Limits {
        steps: 1,
        ..limits()
    };
    let failure = replay(&b.bytes(), &tiny).expect_err("step limit");
    assert_eq!(failure.rule(), "RS.1");
}

#[test]
fn invalid_utf8_name() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    b.decl("x", bool_ty, true_);
    let mut bytes = b.bytes();
    let header = 16;
    let node_bytes = 2; // Bool and True, no fields
    let name_at = header + node_bytes + 4;
    bytes[name_at] = 0xFF;
    let failure = replay(&bytes, &limits()).expect_err("bad utf-8");
    assert_eq!(failure.rule(), "FMT.6");
}

#[test]
fn declaration_root_out_of_range() {
    let mut b = Builder::new();
    b.node(1, &[]);
    b.decl("x", 5, 0);
    let failure = replay(&b.bytes(), &limits()).expect_err("root out of range");
    assert_eq!(failure.rule(), "FMT.8");
}

#[test]
fn unannotated_lambda_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let var = b.node(4, &[0]);
    let lam = b.node(7, &[var]);
    b.decl("f", bool_ty, lam);
    let failure = run(&b).expect_err("bare lambda");
    assert_eq!(failure.rule(), "TY.5");
}

#[test]
fn application_of_non_function_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let zero = b.node(14, &[]);
    let true_ = b.node(2, &[]);
    let app = b.node(8, &[zero, true_]);
    b.decl("x", bool_ty, app);
    let failure = run(&b).expect_err("zero is not a function");
    assert_eq!(failure.rule(), "TY.6");
}

#[test]
fn pair_against_non_sigma_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let false_ = b.node(3, &[]);
    let pair = b.node(10, &[true_, false_]);
    b.decl("p", bool_ty, pair);
    let failure = run(&b).expect_err("pair at Bool");
    assert_eq!(failure.rule(), "TY.8");
}

#[test]
fn second_projection_of_non_pair_is_rejected() {
    let mut b = Builder::new();
    let bool_ty = b.node(1, &[]);
    let true_ = b.node(2, &[]);
    let snd = b.node(12, &[true_]);
    b.decl("x", bool_ty, snd);
    let failure = run(&b).expect_err("snd of Bool");
    assert_eq!(failure.rule(), "TY.10");
}

#[test]
fn globals_can_be_referenced() {
    let mut b = Builder::new();
    let nat = b.node(13, &[]);
    let zero = b.node(14, &[]);
    b.decl("n", nat, zero);
    let global = b.node(5, &[0]);
    let suc = b.node(15, &[global]);
    b.decl("s", nat, suc);
    let snapshot = run(&b).expect("globals");
    assert_eq!(snapshot.normal(1).as_deref(), Some("(suc zero)"));
}

#[test]
fn deep_type_hits_the_depth_limit() {
    let handle = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let mut b = Builder::new();
            let bool_ty = b.node(1, &[]);
            let mut current = bool_ty;
            for _ in 0..400 {
                current = b.node(6, &[bool_ty, current]);
            }
            b.decl("deep", current, bool_ty);
            run(&b).expect_err("depth limit")
        })
        .expect("spawn");
    let failure = handle.join().expect("join");
    assert_eq!(failure.kind(), Kind::ResourceLimit);
    assert_eq!(failure.rule(), "RS.5");
}

#[test]
fn unknown_tag_is_encoding_error() {
    let mut b = Builder::new();
    b.node(1, &[]);
    let mut bytes = b.bytes();
    bytes[16] = 200;
    let failure = replay(&bytes, &limits()).expect_err("unknown tag");
    assert_eq!(failure.rule(), "FMT.4");
}
