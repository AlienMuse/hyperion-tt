//! Hyperion-TT command line. Untrusted driver: every package is replayed by
//! the kernel from an empty snapshot.

mod bench;
mod json;
mod mcp;

use std::process::ExitCode;

use hyperion_kernel::{Limits, Snapshot, replay};

/// Stack of the thread that runs every command: RS.5 asks callers of the
/// checker for at least 8 MiB, and debug builds need more per frame.
const CHECKER_STACK: usize = 64 << 20;

fn main() -> ExitCode {
    match std::thread::Builder::new()
        .name("hyperion".to_owned())
        .stack_size(CHECKER_STACK)
        .spawn(run)
    {
        Ok(handle) => handle.join().unwrap_or(ExitCode::from(3)),
        Err(error) => {
            eprintln!("cannot start the checker thread: {error}");
            ExitCode::from(3)
        }
    }
}

fn run() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [command, path] if command == "check" || command == "replay" => {
            let bytes = match read_source(command, path) {
                Ok(bytes) => bytes,
                Err(message) => {
                    eprintln!("{message}");
                    return ExitCode::from(2);
                }
            };
            match replay(&bytes, &Limits::default()) {
                Ok(snapshot) => {
                    print_snapshot(&snapshot);
                    ExitCode::SUCCESS
                }
                Err(failure) => {
                    eprintln!("{failure}");
                    ExitCode::from(1)
                }
            }
        }
        [command, path, index] if command == "normalize" => {
            let bytes = match std::fs::read(path) {
                Ok(bytes) => bytes,
                Err(error) => {
                    eprintln!("cannot read {path}: {error}");
                    return ExitCode::from(2);
                }
            };
            match replay(&bytes, &Limits::default()) {
                Ok(snapshot) => {
                    let Ok(index) = index.parse::<usize>() else {
                        eprintln!("normalize needs a declaration index");
                        return ExitCode::from(2);
                    };
                    match snapshot.normal(index) {
                        Some(normal) => {
                            println!("{normal}");
                            ExitCode::SUCCESS
                        }
                        None => {
                            eprintln!("no declaration {index}");
                            ExitCode::from(1)
                        }
                    }
                }
                Err(failure) => {
                    eprintln!("{failure}");
                    ExitCode::from(1)
                }
            }
        }
        [command, source, output] if command == "compile" => {
            let text = match std::fs::read_to_string(source) {
                Ok(text) => text,
                Err(error) => {
                    eprintln!("cannot read {source}: {error}");
                    return ExitCode::from(2);
                }
            };
            match hyperion_front::compile_with_obligations(&text) {
                Ok((bytes, obligations)) => {
                    if let Err(error) = std::fs::write(output, &bytes) {
                        eprintln!("cannot write {output}: {error}");
                        return ExitCode::from(2);
                    }
                    let path = obligation_path(output);
                    if let Err(error) = std::fs::write(&path, obligations_json(&obligations)) {
                        eprintln!("cannot write {path}: {error}");
                        return ExitCode::from(2);
                    }
                    print_obligations(&obligations);
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("elaboration: {message}");
                    ExitCode::from(1)
                }
            }
        }
        [command, path] if command == "obligations" => {
            let text = match std::fs::read_to_string(path) {
                Ok(text) => text,
                Err(error) => {
                    eprintln!("cannot read {path}: {error}");
                    return ExitCode::from(2);
                }
            };
            match json::parse(&text) {
                Ok(document) => {
                    print_obligations_document(&document);
                    ExitCode::SUCCESS
                }
                Err(message) => {
                    eprintln!("cannot parse {path}: {message}");
                    ExitCode::from(1)
                }
            }
        }
        [command, source, output] if command == "prove" => prove(source, output),
        [command] if command == "mcp" => mcp::serve(),
        [command] if command == "bench" => {
            println!("{}", bench::run().to_text());
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!(
                "usage:\n  hyperion check <source.ht>\n  hyperion replay <package.htt>\n  hyperion normalize <package.htt> <index>\n  hyperion compile <source.ht> <package.htt>\n  hyperion prove <source.ht> <expanded.ht>"
            );
            ExitCode::from(2)
        }
    }
}

/// Run the tactics of a source and write the expanded, tactic-free source.
fn prove(source: &str, output: &str) -> ExitCode {
    let text = match std::fs::read_to_string(source) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("cannot read {source}: {error}");
            return ExitCode::from(2);
        }
    };
    let expansion = match hyperion_tactic::expand(&text, &Limits::default()) {
        Ok(expansion) => expansion,
        Err(message) => {
            eprintln!("tactic: {message}");
            return ExitCode::from(1);
        }
    };
    // The expansion is replayed from an empty snapshot before it is written.
    let replayed = hyperion_front::compile(&expansion.source).and_then(|bytes| {
        replay(&bytes, &Limits::default()).map_err(|failure| failure.to_string())
    });
    if let Err(message) = replayed {
        eprintln!("kernel: {message}");
        return ExitCode::from(1);
    }
    if let Err(error) = std::fs::write(output, &expansion.source) {
        eprintln!("cannot write {output}: {error}");
        return ExitCode::from(2);
    }
    for proved in &expansion.proved {
        println!(
            "{}: {} kernel probes, {} µs\n  {}",
            proved.name, proved.probes, proved.micros, proved.term
        );
    }
    ExitCode::SUCCESS
}

fn read_source(command: &str, path: &str) -> Result<Vec<u8>, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("cannot read {path}: {error}"))?;
    if command == "check" {
        let text = String::from_utf8(bytes).map_err(|_| format!("{path} is not UTF-8 source"))?;
        // Theorems are proved first; the kernel then replays the expansion.
        let text = if hyperion_tactic::has_tactics(&text) {
            hyperion_tactic::expand(&text, &Limits::default())
                .map_err(|message| format!("tactic: {message}"))?
                .source
        } else {
            text
        };
        hyperion_front::compile(&text).map_err(|message| format!("elaboration: {message}"))
    } else {
        Ok(bytes)
    }
}

/// The obligations file next to a compiled package.
fn obligation_path(output: &str) -> String {
    match output.strip_suffix(".htt") {
        Some(stem) => format!("{stem}.obligations.json"),
        None => format!("{output}.obligations.json"),
    }
}

fn obligations_json(obligations: &[hyperion_front::Obligation]) -> String {
    use json::Json;
    let mut declarations: Vec<(String, Vec<&hyperion_front::Obligation>)> = Vec::new();
    for obligation in obligations {
        match declarations.last_mut() {
            Some((name, items)) if *name == obligation.declaration => items.push(obligation),
            _ => declarations.push((obligation.declaration.clone(), vec![obligation])),
        }
    }
    let entries = declarations
        .into_iter()
        .map(|(name, items)| {
            Json::Obj(vec![
                ("name".to_owned(), Json::Str(name)),
                (
                    "obligations".to_owned(),
                    Json::Arr(
                        items
                            .into_iter()
                            .map(|item| {
                                Json::Obj(vec![
                                    ("name".to_owned(), Json::Str(item.name.clone())),
                                    ("type".to_owned(), Json::Str(item.ty.clone())),
                                    ("status".to_owned(), Json::Str(item.status.to_owned())),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ])
        })
        .collect();
    Json::Obj(vec![("declarations".to_owned(), Json::Arr(entries))]).to_text()
        + "
"
}

fn print_obligations(obligations: &[hyperion_front::Obligation]) {
    if obligations.is_empty() {
        return;
    }
    println!("obligations:");
    for obligation in obligations {
        println!(
            "  {} : {} [{}]",
            obligation.name, obligation.ty, obligation.status
        );
    }
}

fn print_obligations_document(document: &json::Json) {
    let Some(json::Json::Arr(declarations)) = document.get("declarations") else {
        eprintln!("no declarations in the obligations file");
        return;
    };
    for declaration in declarations {
        let name = declaration
            .get("name")
            .and_then(json::Json::as_str)
            .unwrap_or("?");
        println!("{name}:");
        if let Some(json::Json::Arr(items)) = declaration.get("obligations") {
            for item in items {
                let obligation = item.get("name").and_then(json::Json::as_str).unwrap_or("?");
                let ty = item.get("type").and_then(json::Json::as_str).unwrap_or("?");
                let status = item
                    .get("status")
                    .and_then(json::Json::as_str)
                    .unwrap_or("?");
                println!("  {obligation} : {ty} [{status}]");
            }
        }
    }
}

fn print_snapshot(snapshot: &Snapshot) {
    println!("accepted {} declarations", snapshot.len());
    for index in 0..snapshot.len() {
        let name = snapshot.name(index).unwrap_or("<unnamed>");
        let ty = snapshot.ty(index).unwrap_or_else(|| "?".to_owned());
        let normal = snapshot.normal(index).unwrap_or_else(|| "?".to_owned());
        println!("{index}: {name} : {ty} := {normal}");
    }
}
