//! Search acceleration for Hyperion-TT. Untrusted: nothing here decides a
//! judgement. Every candidate this crate keeps is still handed to the kernel,
//! which accepts or rejects it; the filters only discard candidates that a
//! necessary condition already rules out (DESIGN §6.3).
//!
//! The search space is the free De Morgan algebra on `n` dimensions, which is
//! the free bounded distributive lattice on the `2n` literals `x`, `¬x`
//! (negation is the anti-automorphism swapping them). An element is an
//! antichain of clauses: a disjunction of conjunctions of literals, no clause
//! containing another. There are Dedekind-many of them: 6 for one dimension,
//! 168 for two.
//!
//! Evaluated at the `2^n ≤ 64` Boolean corners, an element becomes one `u64`
//! truth table, and a boundary requirement "at these corners the value is
//! this" becomes `((table ^ value) & mask) == 0`. Corner evaluation is a
//! homomorphism of De Morgan algebras onto `{0, 1}`, so the requirement is
//! necessary for a filler; it is not sufficient (`i ∧ ¬i` and `0` agree on
//! every corner), which is why the kernel still decides.
//!
//! [`filter`] provides the backends: a scalar reference, fixed-width lanes
//! that the compiler vectorises (SIMD without `unsafe`), and lanes spread
//! over threads. The GPU backend lives in the separate `accel-gpu` workspace
//! so that this workspace keeps no third-party crate.

pub mod demorgan;
pub mod filter;

pub use demorgan::{Element, MAX_DIMS, Shape, enumerate, table};
pub use filter::{Auto, Backend, Constraint, Lanes, Scalar, THREADS_FROM, Threads};
