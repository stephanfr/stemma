//! The verification engine: it turns Core programs into queries and answers
//! what is proved. It knows nothing about any source language.

pub mod check;
pub mod diff;
mod encode;
mod execute;
pub mod interpret;
pub mod value;

pub use check::{Counterexample, Finding, Options, Outcome, Report, Verdict, check};
pub use diff::{Difference, diff};
pub use execute::{Unsupported, What};

#[cfg(test)]
mod agreement;
