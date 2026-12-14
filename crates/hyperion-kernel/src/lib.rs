//! Hyperion-TT trusted kernel.
//!
//! The kernel decides four judgements: type formation, term checking, type
//! equality and face satisfiability. Everything else — elaboration, caching,
//! parallelism, search — lives outside the trusted base and is re-checked.

#![forbid(unsafe_code)]

mod arena;
mod check;
mod conv;
mod core;
mod ext;
mod face;
mod fsplit;
mod hit;
mod kan;
mod package;
mod print;
mod recor;
mod text;
mod value;

pub use core::{Failure, Kind, Limits};
pub use face::{Dim, Face, Formula, Solver};
pub use package::{CheckedDecl, FORMAT_VERSION, RULE_VERSION, Snapshot, replay};
