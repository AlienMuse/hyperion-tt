//! The obligations file: written by `compile`, read back by `obligations`.

use std::process::Command;

fn binary() -> &'static str {
    env!("CARGO_BIN_EXE_hyperion")
}

#[test]
fn compile_writes_and_obligations_reads_back() {
    let dir = std::env::temp_dir().join("hyperion-obligations-test");
    std::fs::create_dir_all(&dir).expect("temp dir");
    let source = dir.join("sample.ht");
    let package = dir.join("sample.htt");
    let json = dir.join("sample.obligations.json");
    std::fs::write(
        &source,
        "(axiom A (U 0))\n\
         (category K (at 1) (field carrier (U 0) A) (field segal (U 0) A)\n\
           (field complete (U 0) A)\n\
           (obligation K_unit (U 0)))\n",
    )
    .expect("write source");

    let status = Command::new(binary())
        .arg("compile")
        .arg(&source)
        .arg(&package)
        .status()
        .expect("run compile");
    assert!(status.success(), "compile failed");
    assert!(package.exists(), "package was not written");
    assert!(json.exists(), "obligations file was not written");

    let text = std::fs::read_to_string(&json).expect("read obligations");
    assert!(text.contains("\"K_unit\""), "{text}");
    assert!(text.contains("\"status\":\"open\""), "{text}");

    let output = Command::new(binary())
        .arg("obligations")
        .arg(&json)
        .output()
        .expect("run obligations");
    assert!(output.status.success(), "obligations failed");
    let printed = String::from_utf8_lossy(&output.stdout);
    assert!(printed.contains("K:"), "{printed}");
    assert!(printed.contains("K_unit"), "{printed}");

    // The package replays.
    let status = Command::new(binary())
        .arg("replay")
        .arg(&package)
        .status()
        .expect("run replay");
    assert!(status.success(), "replay failed");
}
