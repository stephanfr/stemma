//! The verification engine: it turns Core programs into queries and answers
//! what is proved. It knows nothing about any source language.

pub mod check;
pub mod contract;
pub mod copies;
pub mod diff;
mod encode;
mod execute;
pub mod facts;
pub mod interpret;
pub mod key;
mod loops;
mod memory;
pub mod places;
mod pointer;
mod store;
mod symbols;
pub mod value;
mod whole;

pub use check::{Counterexample, Finding, Options, Outcome, Report, Verdict, check};
pub use contract::Contracts;
pub use diff::{Difference, diff};
pub use execute::{Free, Unsupported, What};
pub use stemma_solver::{Limits, z3_version};
pub use store::shown;

#[cfg(test)]
mod agreement;
