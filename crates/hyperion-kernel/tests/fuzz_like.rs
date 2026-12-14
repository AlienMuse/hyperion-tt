mod common;

use common::Builder;
use hyperion_kernel::{Limits, replay};

fn mutator(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state
}

#[test]
fn random_bytes_never_panic() {
    let mut state = 0x5eed_1234_abcd_9876u64;
    for _ in 0..5000 {
        let word = mutator(&mut state);
        let len = (word % 96) as usize;
        let mut bytes = Vec::with_capacity(len);
        for index in 0..len {
            bytes.push((mutator(&mut state) >> (index % 8 * 8)) as u8);
        }
        let _ = replay(&bytes, &Limits::default());
    }
}

#[test]
fn mutated_packages_never_panic() {
    let mut template = Builder::new();
    let bool_ty = template.node(1, &[]);
    let true_ = template.node(2, &[]);
    let false_ = template.node(3, &[]);
    let path = template.node(25, &[bool_ty, true_, true_]);
    let plam = template.node(26, &[true_]);
    template.decl("p", path, plam);
    template.decl("q", bool_ty, false_);
    let original = template.bytes();

    let mut state = 0xdead_beef_cafe_0001u64;
    for _ in 0..5000 {
        let mut bytes = original.clone();
        let mutations = 1 + (mutator(&mut state) % 4) as usize;
        for _ in 0..mutations {
            let position = (mutator(&mut state) as usize) % bytes.len();
            bytes[position] = (mutator(&mut state) & 0xff) as u8;
        }
        let _ = replay(&bytes, &Limits::default());
    }
}
