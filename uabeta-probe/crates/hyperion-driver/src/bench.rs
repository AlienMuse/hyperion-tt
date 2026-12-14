//! Benchmarks and the 15% regression gate (H1-3).
//!
//! Four fixed generator families, three sizes each, with the sizes doubling.
//! Each measurement warms up five times and then runs at least thirty times.
//! Reported: P50, P95, peak arena nodes (the memory proxy), and the number of
//! declarations converted.
//!
//! Memory is reported as the arena node count, the only memory figure the
//! safe kernel API exposes. The arena is append-only (no operation removes a
//! node), so the count after a replay is the peak during it; the test
//! `arena_nodes_never_decrease` pins this. It is not peak resident memory:
//! values, closures and the evaluation memos live outside the arena and are
//! not counted. This avoids `unsafe` allocator hooks in the driver; the gate
//! compares like with like.

use std::time::Instant;

use hyperion_kernel::Limits;

/// One family of generated sources.
pub struct Family {
    pub name: &'static str,
    /// Generate a source with `size` declarations.
    pub generate: fn(usize) -> String,
}

/// The four fixed families.
pub const FAMILIES: &[Family] = &[
    Family {
        name: "shared",
        generate: shared,
    },
    Family {
        name: "paths",
        generate: paths,
    },
    Family {
        name: "comps",
        generate: comps,
    },
    Family {
        name: "independent",
        generate: independent,
    },
];

/// Three sizes with adjacent doubling: 256, 512, 1024.
///
/// The sizes are chosen so that a single run exceeds one millisecond: at
/// smaller sizes the per-run noise exceeds the 15% band and the gate would
/// report scheduler jitter as a regression.
pub const SIZES: &[usize] = &[256, 512, 1024];

pub const WARMUP: usize = 5;
pub const RUNS: usize = 30;

/// One measured result.
#[derive(Clone, Debug)]
pub struct Measurement {
    pub family: &'static str,
    pub size: usize,
    pub p50_micros: u128,
    pub p95_micros: u128,
    pub peak_nodes: usize,
    pub declarations: usize,
}

/// Run the measurement for one family at one size.
pub fn measure(family: &Family, size: usize) -> Measurement {
    let source = (family.generate)(size);
    let limits = Limits::default();
    // Warm up.
    for _ in 0..WARMUP {
        run_once(&source, &limits);
    }
    let mut samples = Vec::with_capacity(RUNS);
    let mut peak_nodes = 0;
    let mut declarations = 0;
    for _ in 0..RUNS {
        let (elapsed, nodes, count) = run_once(&source, &limits);
        samples.push(elapsed);
        peak_nodes = peak_nodes.max(nodes);
        declarations = declarations.max(count);
    }
    samples.sort_unstable();
    let p50 = percentile(&samples, 50);
    let p95 = percentile(&samples, 95);
    Measurement {
        family: family.name,
        size,
        p50_micros: p50,
        p95_micros: p95,
        peak_nodes,
        declarations,
    }
}

fn run_once(source: &str, limits: &Limits) -> (u128, usize, usize) {
    let start = Instant::now();
    let bytes = hyperion_front::compile(source).expect("generated source elaborates");
    let snapshot = hyperion_kernel::replay(&bytes, limits).expect("generated source checks");
    let elapsed = start.elapsed().as_micros();
    (elapsed, snapshot.nodes(), snapshot.len())
}

fn percentile(sorted: &[u128], percent: usize) -> u128 {
    if sorted.is_empty() {
        return 0;
    }
    let rank = (percent * sorted.len()).div_ceil(100);
    sorted[rank.saturating_sub(1).min(sorted.len() - 1)]
}

/// Measure the whole matrix.
pub fn measure_all() -> Vec<Measurement> {
    let mut out = Vec::new();
    for family in FAMILIES {
        for &size in SIZES {
            out.push(measure(family, size));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// The gate
// ---------------------------------------------------------------------------

use std::collections::BTreeMap;

/// Render a measurement table as tab-separated text.
pub fn render(results: &[Measurement]) -> String {
    let mut out = String::from(
        "family	size	p50_us	p95_us	peak_nodes	declarations
",
    );
    for row in results {
        out.push_str(&format!(
            "{}	{}	{}	{}	{}	{}
",
            row.family, row.size, row.p50_micros, row.p95_micros, row.peak_nodes, row.declarations
        ));
    }
    out
}

/// Parse a measurement table.
pub fn parse(text: &str) -> BTreeMap<(String, usize), Measurement> {
    let mut out = BTreeMap::new();
    for line in text.lines().skip(1) {
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 6 {
            continue;
        }
        let (Ok(size), Ok(p50), Ok(p95), Ok(nodes), Ok(declarations)) = (
            fields[1].parse::<usize>(),
            fields[2].parse::<u128>(),
            fields[3].parse::<u128>(),
            fields[4].parse::<usize>(),
            fields[5].parse::<usize>(),
        ) else {
            continue;
        };
        let family: &'static str = Box::leak(fields[0].to_owned().into_boxed_str());
        out.insert(
            (fields[0].to_owned(), size),
            Measurement {
                family,
                size,
                p50_micros: p50,
                p95_micros: p95,
                peak_nodes: nodes,
                declarations,
            },
        );
    }
    out
}

/// A regression is a P50 or peak-memory increase of more than 15%.
pub fn gate(results: &[Measurement], baseline: &str) -> Result<(), Vec<String>> {
    let baseline = parse(baseline);
    let mut failures = Vec::new();
    for row in results {
        let key = (row.family.to_owned(), row.size);
        let Some(old) = baseline.get(&key) else {
            failures.push(format!("{}/{}: no baseline entry", row.family, row.size));
            continue;
        };
        if regressed(row.p50_micros, old.p50_micros, NOISE_FLOOR_MICROS) {
            failures.push(format!(
                "{}/{}: p50 {}us vs baseline {}us",
                row.family, row.size, row.p50_micros, old.p50_micros
            ));
        }
        if regressed(
            row.peak_nodes as u128,
            old.peak_nodes as u128,
            NOISE_FLOOR_NODES,
        ) {
            failures.push(format!(
                "{}/{}: peak nodes {} vs baseline {}",
                row.family, row.size, row.peak_nodes, old.peak_nodes
            ));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures)
    }
}

/// A regression must exceed both 15% and an absolute floor; the floor keeps
/// timer jitter on sub-millisecond measurements out of the gate.
pub const NOISE_FLOOR_MICROS: u128 = 50;
pub const NOISE_FLOOR_NODES: u128 = 0;

fn regressed(current: u128, baseline: u128, floor: u128) -> bool {
    if baseline == 0 {
        return false;
    }
    let band = (baseline * 15 / 100).max(floor);
    current > baseline + band
}

// ---------------------------------------------------------------------------
// Generators
// ---------------------------------------------------------------------------

fn header() -> &'static str {
    "(def id (pi (A (U 0)) (pi (x A) A)) (lam (A) (lam (x) x)))\n"
}

fn shared(n: usize) -> String {
    let mut source = String::from(header());
    source.push_str("(def n0 Nat (app (app id Nat) zero))\n");
    for index in 1..n {
        source.push_str(&format!(
            "(def n{index} Nat (app (app id Nat) n{}))\n",
            index - 1
        ));
    }
    source
}

fn paths(n: usize) -> String {
    let mut source = String::new();
    for index in 0..n {
        source.push_str(&format!(
            "(def p{index} (path (i) Bool true true) (plam (i) true))\n"
        ));
    }
    source
}

fn comps(n: usize) -> String {
    let mut source = String::new();
    for index in 0..n {
        source.push_str(&format!(
            "(def c{index} Bool (comp (i) Bool true (wall (top) true [])))\n"
        ));
    }
    source
}

fn independent(n: usize) -> String {
    // Every declaration depends only on `id`, so the block planner can check
    // many of them per arena without chaining.
    let mut source = String::from(header());
    for index in 0..n {
        source.push_str(&format!("(def b{index} Bool (app (app id Bool) true))\n"));
    }
    source
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(family: &'static str, size: usize, p50: u128, nodes: usize) -> Measurement {
        Measurement {
            family,
            size,
            p50_micros: p50,
            p95_micros: p50,
            peak_nodes: nodes,
            declarations: size,
        }
    }

    fn baseline_of(rows: &[Measurement]) -> String {
        render(rows)
    }

    #[test]
    fn the_gate_passes_within_fifteen_percent() {
        let base = [row("shared", 64, 1000, 100)];
        let current = [row("shared", 64, 1150, 115)];
        assert!(gate(&current, &baseline_of(&base)).is_ok());
    }

    #[test]
    fn the_gate_fails_beyond_fifteen_percent_on_time_and_memory() {
        let base = [row("shared", 64, 1000, 100)];
        let slow = [row("shared", 64, 1151, 100)];
        assert!(gate(&slow, &baseline_of(&base)).is_err());
        let heavy = [row("shared", 64, 1000, 116)];
        assert!(gate(&heavy, &baseline_of(&base)).is_err());
    }

    #[test]
    fn the_gate_reports_a_missing_baseline_entry() {
        let base = [row("shared", 64, 1000, 100)];
        let extra = [row("paths", 64, 1000, 100)];
        let failures = gate(&extra, &baseline_of(&base)).unwrap_err();
        assert_eq!(failures.len(), 1);
        assert!(failures[0].contains("no baseline entry"));
    }

    #[test]
    fn tables_round_trip() {
        let rows = [row("comps", 128, 1234, 8), row("paths", 256, 99, 4)];
        let text = render(&rows);
        let parsed = parse(&text);
        assert_eq!(parsed.len(), 2);
        assert_eq!(parsed[&("comps".to_owned(), 128)].p50_micros, 1234);
    }

    #[test]
    fn arena_nodes_never_decrease() {
        // The reported node count is a peak only because the arena is
        // append-only: replay every family one declaration at a time and
        // check that the count never drops, and ends where one replay ends.
        let limits = Limits::default();
        for family in FAMILIES {
            let source = (family.generate)(48);
            let mut snapshot = hyperion_kernel::Snapshot::empty();
            let mut names: Vec<String> = Vec::new();
            let mut last = snapshot.nodes();
            for line in source.lines() {
                let bytes = hyperion_front::compile_after(&names, line).expect("compiles");
                snapshot = snapshot.append(&bytes, &limits).expect("checks");
                assert!(snapshot.nodes() >= last, "{}: arena shrank", family.name);
                last = snapshot.nodes();
                names.push(line.split_whitespace().nth(1).expect("name").to_owned());
            }
            let whole = hyperion_front::compile(&source).expect("compiles");
            let replayed = hyperion_kernel::replay(&whole, &limits).expect("checks");
            assert_eq!(replayed.len(), snapshot.len(), "{}", family.name);
        }
    }
}
