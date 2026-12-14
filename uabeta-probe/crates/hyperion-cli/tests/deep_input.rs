//! Deep and malformed sources end in a verdict, never in a crash: the CLI
//! runs every command on a large stack (RS.5) and the front end rejects short
//! forms (FE.1). Debug builds overflowed the main thread near depth 180.

use std::process::Command;

fn check(name: &str, source: &str) -> (Option<i32>, String) {
    let dir = std::env::temp_dir().join("hyperion-deep-input-test");
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join(name);
    std::fs::write(&path, source).expect("write source");
    let output = Command::new(env!("CARGO_BIN_EXE_hyperion"))
        .arg("check")
        .arg(&path)
        .output()
        .expect("run check");
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

fn nested(depth: usize) -> String {
    format!(
        "(def t Nat {}zero{})",
        "(suc ".repeat(depth),
        ")".repeat(depth)
    )
}

#[test]
fn deep_terms_are_accepted_or_hit_the_depth_limit() {
    let (code, _) = check("deep60.ht", &nested(60));
    assert_eq!(code, Some(0));
    for depth in [180, 250] {
        let (code, stderr) = check(&format!("deep{depth}.ht"), &nested(depth));
        assert_eq!(code, Some(1), "depth {depth}: {stderr}");
        assert!(stderr.contains("RS.5"), "depth {depth}: {stderr}");
    }
}

#[test]
fn short_forms_and_runaway_nesting_are_errors() {
    for (name, source) in [
        ("short.ht", "(def t Bool (nat-elim))".to_owned()),
        (
            "wall.ht",
            "(def t Bool (comp (i) Bool true (wall (top))))".to_owned(),
        ),
        ("open.ht", "(".repeat(100_000)),
    ] {
        let (code, stderr) = check(name, &source);
        assert_eq!(code, Some(2), "{name}: {stderr}");
    }
}
