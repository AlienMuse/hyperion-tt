//! `gpu-bench`: time every filter backend on the same tables and check that
//! all of them return the reference indices.
//!
//! Two GPU columns: `gpu` is one-shot (upload, filter, read back the bitmap);
//! `gpu_res` keeps the tables resident and times one constraint (filter and
//! read back only), the case of one candidate space searched for many goals.
//! `upload_us` is the one-time upload of the resident tables.

use std::time::Instant;

use hyperion_accel::{Auto, Backend, Constraint, Lanes, Scalar, Threads};
use hyperion_accel_gpu::Gpu;

const WARMUP: usize = 3;
const RUNS: usize = 15;

fn random_tables(count: usize, seed: u64) -> Vec<u64> {
    let mut s = seed;
    (0..count)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        })
        .collect()
}

fn median(mut run: impl FnMut()) -> u128 {
    for _ in 0..WARMUP {
        run();
    }
    let mut samples: Vec<u128> = (0..RUNS)
        .map(|_| {
            let start = Instant::now();
            run();
            start.elapsed().as_micros()
        })
        .collect();
    samples.sort_unstable();
    samples[RUNS / 2]
}

fn main() {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let gpu = Gpu::new();
    match &gpu {
        Some(g) => println!("# adapter: {}", g.adapter),
        None => println!("# adapter: none (GPU columns skipped)"),
    }
    println!("# threads: {threads}; warm-up {WARMUP}, runs {RUNS}, median microseconds");
    let (threaded, auto) = (Threads(threads), Auto(threads));
    let mut backends: Vec<&dyn Backend> = vec![&Scalar, &Lanes, &threaded, &auto];
    if let Some(g) = &gpu {
        backends.push(g);
    }
    print!("tables\tkept");
    for b in &backends {
        print!("\t{}", b.name());
    }
    if gpu.is_some() {
        print!("\tgpu_res\tupload");
    }
    println!();
    // Four corners fixed: about 1/16 of random tables survive.
    let c = Constraint {
        mask: 0x8000_0400_0020_0001,
        value: 0x8000_0000_0020_0000,
    };
    for log in [16, 20, 22, 24] {
        let tables = random_tables(1 << log, 0x2545_f491_4f6c_dd1d ^ log);
        let reference = Scalar.select(&tables, c);
        print!("2^{log}\t{}", reference.len());
        for b in &backends {
            assert_eq!(
                b.select(&tables, c),
                reference,
                "{} disagrees at 2^{log}",
                b.name()
            );
            print!(
                "\t{}",
                median(|| drop(std::hint::black_box(b.select(&tables, c))))
            );
        }
        if let Some(g) = &gpu {
            let start = Instant::now();
            let resident = g.upload(&tables);
            let upload = start.elapsed().as_micros();
            assert_eq!(
                g.select_resident(&resident, c),
                reference,
                "resident disagrees"
            );
            let filter = median(|| drop(std::hint::black_box(g.select_resident(&resident, c))));
            print!("\t{filter}\t{upload}");
        }
        println!();
    }
}
