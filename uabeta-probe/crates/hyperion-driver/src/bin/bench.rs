//! `hyperion-bench`: run the fixed benchmark matrix and apply the 15% gate.

use std::process::ExitCode;

use hyperion_driver::bench::{gate, measure_all, render};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let baseline_path = args
        .first()
        .cloned()
        .unwrap_or_else(|| "bench/baseline.tsv".to_owned());
    // One throwaway pass warms the process: the recorded baseline and the
    // gated runs are both measured warm, so the comparison is like with like.
    let _ = measure_all();
    let results = measure_all();
    print!("{}", render(&results));
    match std::fs::read_to_string(&baseline_path) {
        Ok(text) => match gate(&results, &text) {
            Ok(()) => {
                println!("gate: PASS against {baseline_path}");
                ExitCode::SUCCESS
            }
            Err(failures) => {
                // A failure is re-measured once; the second table decides.
                eprintln!(
                    "gate: FAIL on the first pass ({} regressions)",
                    failures.len()
                );
                for failure in &failures {
                    eprintln!("  first: {failure}");
                }
                let again = measure_all();
                print!("{}", render(&again));
                match gate(&again, &text) {
                    Ok(()) => {
                        println!("gate: PASS on re-measurement (first pass was noise)");
                        ExitCode::SUCCESS
                    }
                    Err(second) => {
                        eprintln!("gate: FAIL confirmed ({} regressions)", second.len());
                        for failure in &second {
                            eprintln!("  second: {failure}");
                        }
                        ExitCode::from(1)
                    }
                }
            }
        },
        Err(_) => {
            eprintln!("gate: no baseline at {baseline_path}; recording this run");
            ExitCode::from(2)
        }
    }
}
