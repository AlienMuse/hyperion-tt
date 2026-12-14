//! Bit-parallel boundary filters over truth tables.
//!
//! A [`Constraint`] keeps the tables `t` with `((t ^ value) & mask) == 0`.
//! Every backend returns the indices of the kept tables in increasing order,
//! so all backends are interchangeable and their results comparable.

/// "At the corners in `mask`, the table equals `value`."
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Constraint {
    pub mask: u64,
    pub value: u64,
}

impl Constraint {
    /// No requirement: every table is kept.
    pub const ANY: Constraint = Constraint { mask: 0, value: 0 };

    /// Require `value` at each listed corner.
    pub fn at(corners: &[(usize, bool)]) -> Self {
        let mut c = Self::ANY;
        for &(corner, value) in corners {
            c.mask |= 1 << corner;
            c.value |= u64::from(value) << corner;
        }
        c
    }

    pub fn keeps(&self, table: u64) -> bool {
        (table ^ self.value) & self.mask == 0
    }
}

/// A filter backend.
pub trait Backend {
    fn name(&self) -> &'static str;
    /// Indices of the kept tables, increasing.
    fn select(&self, tables: &[u64], constraint: Constraint) -> Vec<u32>;
}

/// The reference: one table at a time.
pub struct Scalar;

impl Backend for Scalar {
    fn name(&self) -> &'static str {
        "scalar"
    }
    fn select(&self, tables: &[u64], constraint: Constraint) -> Vec<u32> {
        (0..tables.len())
            .filter(|&i| constraint.keeps(tables[i]))
            .map(|i| i as u32)
            .collect()
    }
}

/// Tables per lane group. Eight `u64` fill one AVX-512 register, two AVX2 or
/// four SSE2 registers; the fixed-width loop below has no branches, so the
/// compiler emits vector XOR, AND and compare for it (SIMD without `unsafe`).
pub const LANES: usize = 8;

fn lanes_into(tables: &[u64], constraint: Constraint, offset: u32, out: &mut Vec<u32>) {
    let (value, mask) = (constraint.value, constraint.mask);
    let (groups, remainder) = tables.as_chunks::<LANES>();
    let mut base = offset;
    for lanes in groups {
        let mut keep = 0u32;
        for (k, &t) in lanes.iter().enumerate() {
            keep |= u32::from((t ^ value) & mask == 0) << k;
        }
        while keep != 0 {
            out.push(base + keep.trailing_zeros());
            keep &= keep - 1;
        }
        base += LANES as u32;
    }
    for (k, &t) in remainder.iter().enumerate() {
        if (t ^ value) & mask == 0 {
            out.push(base + k as u32);
        }
    }
}

/// Fixed-width lane groups on one thread.
pub struct Lanes;

impl Backend for Lanes {
    fn name(&self) -> &'static str {
        "lanes"
    }
    fn select(&self, tables: &[u64], constraint: Constraint) -> Vec<u32> {
        let mut out = Vec::new();
        lanes_into(tables, constraint, 0, &mut out);
        out
    }
}

/// Lane groups spread over `n` threads; each thread takes one contiguous
/// slice and the slices are concatenated in order, so the result is the same
/// for every thread count.
pub struct Threads(pub usize);

impl Backend for Threads {
    fn name(&self) -> &'static str {
        "threads"
    }
    fn select(&self, tables: &[u64], constraint: Constraint) -> Vec<u32> {
        let workers = self.0.max(1);
        let per = tables.len().div_ceil(workers).div_ceil(LANES) * LANES;
        if workers == 1 || per == 0 {
            return Lanes.select(tables, constraint);
        }
        let parts: Vec<Vec<u32>> = std::thread::scope(|scope| {
            let handles: Vec<_> = tables
                .chunks(per)
                .enumerate()
                .map(|(index, slice)| {
                    scope.spawn(move || {
                        let mut out = Vec::new();
                        lanes_into(slice, constraint, (index * per) as u32, &mut out);
                        out
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("filter thread"))
                .collect()
        });
        parts.concat()
    }
}

/// Smallest input for which [`Auto`] spreads the work over threads. Measured
/// on 2026-12-12 (20 hardware threads): lanes win at 2^20 tables, threads at
/// 2^22, where the scan outweighs starting the threads.
pub const THREADS_FROM: usize = 1 << 22;

/// Lanes on one thread below [`THREADS_FROM`] tables, `n` threads above.
pub struct Auto(pub usize);

impl Backend for Auto {
    fn name(&self) -> &'static str {
        "auto"
    }
    fn select(&self, tables: &[u64], constraint: Constraint) -> Vec<u32> {
        if tables.len() < THREADS_FROM {
            Lanes.select(tables, constraint)
        } else {
            Threads(self.0).select(tables, constraint)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn all_backends_agree_with_the_reference() {
        let backends: [&dyn Backend; 6] = [
            &Scalar,
            &Lanes,
            &Threads(2),
            &Threads(3),
            &Threads(8),
            &Auto(4),
        ];
        for count in [0, 1, 7, 8, 9, 63, 64, 65, 1000, 4099] {
            let tables = random_tables(count, 0x9e37_79b9_7f4a_7c15 ^ count as u64);
            for constraint in [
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
                    mask: u64::MAX,
                    value: tables.get(count / 2).copied().unwrap_or(0),
                },
            ] {
                let expected = Scalar.select(&tables, constraint);
                for backend in backends {
                    assert_eq!(
                        backend.select(&tables, constraint),
                        expected,
                        "{} on {count}",
                        backend.name()
                    );
                }
            }
        }
    }

    #[test]
    fn auto_crosses_to_threads_with_the_same_result() {
        let tables = random_tables(THREADS_FROM + 5, 0x2545_f491_4f6c_dd1d);
        let c = Constraint {
            mask: 0x8000_0400_0020_0001,
            value: 0x8000_0000_0020_0000,
        };
        assert_eq!(Auto(4).select(&tables, c), Scalar.select(&tables, c));
    }

    #[test]
    fn corner_constraints_select_the_right_elements() {
        use crate::demorgan::{Shape, enumerate, table};
        let all = enumerate(Shape::complete(2));
        let tables: Vec<u64> = all.iter().map(|e| table(2, e)).collect();
        // Value 0 at (0,0) and 1 at (1,1): elements such as i, j, i ∧ j, i ∨ j.
        let c = Constraint::at(&[(0, false), (3, true)]);
        let kept = Lanes.select(&tables, c);
        assert!(!kept.is_empty() && kept.len() < all.len());
        for &k in &kept {
            assert!(c.keeps(tables[k as usize]));
        }
    }
}
