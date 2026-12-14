//! The free De Morgan algebra on `n ≤ 6` dimensions, as antichains of clauses.
//!
//! Literal `2k` is dimension `k`, literal `2k + 1` its negation. A clause is a
//! bit set of literals (a conjunction; the empty clause is `1`); an element is
//! a sorted antichain of clauses (a disjunction; the empty antichain is `0`).

/// Largest dimension count: `2^6 = 64` corners fill one `u64`.
pub const MAX_DIMS: usize = 6;

/// An element of the free De Morgan algebra: a sorted antichain of clauses.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Element {
    pub clauses: Vec<u16>,
}

impl Element {
    /// Literal occurrences, the size used to order candidates.
    pub fn literals(&self) -> u32 {
        self.clauses.iter().map(|c| c.count_ones()).sum()
    }
}

/// Bounds of an enumeration.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    /// Dimensions, at most [`MAX_DIMS`].
    pub dims: usize,
    /// Most literals in one clause.
    pub width: usize,
    /// Most clauses in one element.
    pub clauses: usize,
}

impl Shape {
    /// Every element: no bound on width or clause count.
    pub fn complete(dims: usize) -> Self {
        Self {
            dims,
            width: 2 * dims,
            clauses: usize::MAX,
        }
    }
}

fn full(dims: usize) -> u64 {
    let corners = 1u32 << dims;
    if corners == 64 {
        u64::MAX
    } else {
        (1u64 << corners) - 1
    }
}

/// The truth table of one literal over the corners.
fn literal_table(dims: usize, literal: usize) -> u64 {
    let (dim, negated) = (literal / 2, literal % 2 == 1);
    let mut table = 0u64;
    for corner in 0..(1usize << dims) {
        if ((corner >> dim) & 1 == 1) != negated {
            table |= 1 << corner;
        }
    }
    table
}

/// The truth table of an element: bit `c` is its value at corner `c`, where
/// dimension `k` is `(c >> k) & 1`.
pub fn table(dims: usize, element: &Element) -> u64 {
    let literals: Vec<u64> = (0..2 * dims).map(|l| literal_table(dims, l)).collect();
    element.clauses.iter().fold(0, |acc, &clause| {
        let conj = (0..2 * dims)
            .filter(|l| clause >> l & 1 == 1)
            .fold(full(dims), |t, l| t & literals[l]);
        acc | conj
    })
}

/// Every element within `shape`, ordered by clause count, then literal count,
/// then clauses: smaller candidates first, deterministically.
pub fn enumerate(shape: Shape) -> Vec<Element> {
    assert!(shape.dims <= MAX_DIMS, "at most {MAX_DIMS} dimensions");
    let mut clauses: Vec<u16> = (0..1u32 << (2 * shape.dims))
        .map(|c| c as u16)
        .filter(|c| c.count_ones() as usize <= shape.width)
        .collect();
    clauses.sort_by_key(|c| (c.count_ones(), *c));
    let mut out = vec![Element { clauses: vec![] }];
    let mut chosen = Vec::new();
    extend(&clauses, 0, shape.clauses, &mut chosen, &mut out);
    out.sort_by(|a, b| {
        (a.clauses.len(), a.literals(), &a.clauses).cmp(&(
            b.clauses.len(),
            b.literals(),
            &b.clauses,
        ))
    });
    out
}

/// Add every antichain that extends `chosen` with clauses from `start` on.
fn extend(
    clauses: &[u16],
    start: usize,
    room: usize,
    chosen: &mut Vec<u16>,
    out: &mut Vec<Element>,
) {
    if chosen.len() == room {
        return;
    }
    for index in start..clauses.len() {
        let clause = clauses[index];
        // Antichain: neither clause contains the other.
        if chosen
            .iter()
            .any(|&c| c & clause == c || c & clause == clause)
        {
            continue;
        }
        chosen.push(clause);
        let mut element = chosen.clone();
        element.sort_unstable();
        out.push(Element { clauses: element });
        extend(clauses, index + 1, room, chosen, out);
        chosen.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_enumerations_have_dedekind_size() {
        // Free De Morgan algebra on n generators = free bounded distributive
        // lattice on 2n generators: D(2) = 6, D(4) = 168, D(6) = 7,828,354.
        assert_eq!(enumerate(Shape::complete(1)).len(), 6);
        assert_eq!(enumerate(Shape::complete(2)).len(), 168);
    }

    #[test]
    fn elements_are_distinct_antichains() {
        let all = enumerate(Shape::complete(2));
        let mut seen = std::collections::HashSet::new();
        for e in &all {
            assert!(seen.insert(e.clone()));
            for a in &e.clauses {
                for b in &e.clauses {
                    assert!(a == b || a & b != *a, "{e:?} is not an antichain");
                }
            }
        }
    }

    #[test]
    fn tables_match_corner_evaluation() {
        // i ∧ ¬j over two dimensions: true only at corner i=1, j=0, i.e. c=1.
        let e = Element {
            clauses: vec![0b1001],
        };
        assert_eq!(table(2, &e), 0b0010);
        // 0 and 1.
        assert_eq!(table(2, &Element { clauses: vec![] }), 0);
        assert_eq!(table(2, &Element { clauses: vec![0] }), 0b1111);
        // i ∧ ¬i is 0 on every corner yet a different element.
        assert_eq!(
            table(
                1,
                &Element {
                    clauses: vec![0b11]
                }
            ),
            0
        );
        assert_eq!(table(6, &Element { clauses: vec![0] }), u64::MAX);
    }

    #[test]
    fn bounded_shapes_are_prefixes_of_the_order() {
        let small = enumerate(Shape {
            dims: 3,
            width: 2,
            clauses: 2,
        });
        assert!(small.iter().all(|e| e.clauses.len() <= 2));
        assert!(
            small
                .iter()
                .all(|e| e.clauses.iter().all(|c| c.count_ones() <= 2))
        );
        assert!(small.windows(2).all(
            |w| (w[0].clauses.len(), w[0].literals()) <= (w[1].clauses.len(), w[1].literals())
        ));
    }
}
