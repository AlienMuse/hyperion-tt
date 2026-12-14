//! Fixed benchmark generators. Untrusted driver code.

use std::time::Instant;

use hyperion_kernel::{Limits, replay};

use crate::json::Json;

const WARMUP: usize = 5;
const RUNS: usize = 30;
const SIZE: usize = 400;

pub fn run() -> Json {
    let results = vec![
        measure("shared", &shared_source(SIZE)),
        measure("paths", &paths_source(SIZE)),
        measure("comps", &comps_source(SIZE)),
        measure_append("append", SIZE),
    ];
    Json::Obj(vec![
        ("runs".to_owned(), Json::Num(RUNS as i64)),
        ("warmup".to_owned(), Json::Num(WARMUP as i64)),
        ("results".to_owned(), Json::Arr(results)),
    ])
}

fn shared_source(n: usize) -> String {
    let mut source = String::from("(def id (pi (A (U 0)) (pi (x A) A)) (lam (A) (lam (x) x)))\n");
    source.push_str("(def n0 Nat (app (app id Nat) zero))\n");
    for index in 1..n {
        source.push_str(&format!(
            "(def n{index} Nat (app (app id Nat) n{}))\n",
            index - 1
        ));
    }
    source
}

fn paths_source(n: usize) -> String {
    let mut source = String::new();
    for index in 0..n {
        source.push_str(&format!(
            "(def p{index} (path (i) Bool true true) (plam (i) true))\n"
        ));
    }
    source
}

fn comps_source(n: usize) -> String {
    let mut source = String::new();
    for index in 0..n {
        source.push_str(&format!(
            "(def c{index} Bool (comp (i) Bool false (wall (eq i 1) true [])))\n"
        ));
    }
    source
}

fn measure(name: &str, source: &str) -> Json {
    let bytes = match hyperion_front::compile(source) {
        Ok(bytes) => bytes,
        Err(message) => return error_json(name, &message),
    };
    let limits = Limits::default();
    let mut samples = Vec::with_capacity(RUNS);
    let mut nodes = 0;
    for run in 0..WARMUP + RUNS {
        let start = Instant::now();
        let snapshot = match replay(&bytes, &limits) {
            Ok(snapshot) => snapshot,
            Err(failure) => return error_json(name, &failure.to_string()),
        };
        let elapsed = start.elapsed().as_micros() as u64;
        nodes = snapshot.nodes();
        if run >= WARMUP {
            samples.push(elapsed);
        }
    }
    samples.sort_unstable();
    Json::Obj(vec![
        ("name".to_owned(), Json::Str(name.to_owned())),
        (
            "declarations".to_owned(),
            Json::Num(replay(&bytes, &limits).map(|s| s.len() as i64).unwrap_or(0)),
        ),
        ("nodes".to_owned(), Json::Num(nodes as i64)),
        ("bytes".to_owned(), Json::Num(bytes.len() as i64)),
        (
            "min_us".to_owned(),
            Json::Num(samples.first().copied().unwrap_or(0) as i64),
        ),
        (
            "median_us".to_owned(),
            Json::Num(samples.get(samples.len() / 2).copied().unwrap_or(0) as i64),
        ),
    ])
}

fn measure_append(name: &str, n: usize) -> Json {
    let base = "(def seed Bool true)";
    let bytes = match hyperion_front::compile(base) {
        Ok(bytes) => bytes,
        Err(message) => return error_json(name, &message),
    };
    let limits = Limits::default();
    let snapshot = match replay(&bytes, &limits) {
        Ok(snapshot) => snapshot,
        Err(failure) => return error_json(name, &failure.to_string()),
    };
    let mut source = String::new();
    source.push_str("(def a0 Bool true)\n");
    for index in 1..n {
        source.push_str(&format!("(def a{index} Bool true)\n"));
    }
    let appended = match hyperion_front::compile(&source) {
        Ok(bytes) => bytes,
        Err(message) => return error_json(name, &message),
    };
    let mut samples = Vec::with_capacity(RUNS);
    let mut nodes = 0;
    for run in 0..WARMUP + RUNS {
        let start = Instant::now();
        let extended = match snapshot.append(&appended, &limits) {
            Ok(extended) => extended,
            Err(failure) => return error_json(name, &failure.to_string()),
        };
        let elapsed = start.elapsed().as_micros() as u64;
        nodes = extended.nodes();
        if run >= WARMUP {
            samples.push(elapsed);
        }
    }
    samples.sort_unstable();
    Json::Obj(vec![
        ("name".to_owned(), Json::Str(name.to_owned())),
        ("declarations".to_owned(), Json::Num(n as i64)),
        ("nodes".to_owned(), Json::Num(nodes as i64)),
        ("bytes".to_owned(), Json::Num(appended.len() as i64)),
        (
            "min_us".to_owned(),
            Json::Num(samples.first().copied().unwrap_or(0) as i64),
        ),
        (
            "median_us".to_owned(),
            Json::Num(samples.get(samples.len() / 2).copied().unwrap_or(0) as i64),
        ),
        (
            "note".to_owned(),
            Json::Str("append to a checked prefix".to_owned()),
        ),
    ])
}

fn error_json(name: &str, message: &str) -> Json {
    Json::Obj(vec![
        ("name".to_owned(), Json::Str(name.to_owned())),
        ("error".to_owned(), Json::Str(message.to_owned())),
    ])
}
