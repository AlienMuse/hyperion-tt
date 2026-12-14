//! The GPU backend returns exactly the indices of the scalar reference.
//! Without a usable adapter the test reports it and passes: the GPU is an
//! optional accelerator, never a requirement.

use hyperion_accel::{Backend, Constraint, Scalar, Shape, enumerate, table};
use hyperion_accel_gpu::Gpu;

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

#[test]
fn gpu_agrees_with_the_scalar_reference() {
    let Some(gpu) = Gpu::new() else {
        eprintln!("no GPU adapter: skipped");
        return;
    };
    eprintln!("adapter: {}", gpu.adapter);
    for count in [1, 31, 32, 33, 1000, 4099, 1 << 16, (1 << 20) + 7] {
        let tables = random_tables(count, 0x9e37_79b9_7f4a_7c15 ^ count as u64);
        for c in [
            Constraint::ANY,
            Constraint {
                mask: 0b11,
                value: 0b01,
            },
            Constraint {
                mask: 0xff,
                value: 0x5a,
            },
            Constraint {
                mask: 0xffff_0000_0000_00ff,
                value: 0x1234_0000_0000_0042,
            },
            Constraint {
                mask: u64::MAX,
                value: tables[count / 2],
            },
        ] {
            assert_eq!(
                gpu.select(&tables, c),
                Scalar.select(&tables, c),
                "{count} tables, {c:?}"
            );
        }
    }
    // Resident tables answer many constraints after one upload.
    let tables = random_tables((1 << 20) + 3, 7);
    let resident = gpu.upload(&tables);
    for k in 0..16u64 {
        let c = Constraint {
            mask: 0x0101_0101_0101_0101 << (k % 8),
            value: k.wrapping_mul(0x9e37_79b9_7f4a_7c15),
        };
        assert_eq!(
            gpu.select_resident(&resident, c),
            Scalar.select(&tables, c),
            "resident {k}"
        );
    }
    // The real search space: the 168 elements of the free De Morgan square.
    let tables: Vec<u64> = enumerate(Shape::complete(2))
        .iter()
        .map(|e| table(2, e))
        .collect();
    let c = Constraint::at(&[(0, false), (3, true)]);
    assert_eq!(gpu.select(&tables, c), Scalar.select(&tables, c));
}
