//! The spec language: definitions and contracts, written between the prose of
//! a chapter. It has one syntax for all source languages. What it knows about a
//! program comes from the types and names in its package.

pub mod chapter;
pub mod checked;
pub mod english;
mod parse;
pub mod resolve;
pub mod syntax;

pub mod set;

pub use parse::{Piece, parse, pieces};

/// A place in a text, counted from 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Place {
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{}:{}: {message}", at.line, at.column)]
pub struct Error {
    pub at: Place,
    pub message: String,
}

pub type Result<T> = std::result::Result<T, Error>;

pub(crate) fn error<T>(at: Place, message: impl Into<String>) -> Result<T> {
    Err(Error { at, message: message.into() })
}

/// Specs come from any user, so their size is limited before it can hurt.
pub mod limits {
    /// Of one formal block, in bytes.
    pub const TEXT: usize = 1 << 20;
    /// Expressions inside expressions, as written.
    pub const NESTING: u32 = 64;
    /// The same after definitions are filled in.
    pub const DEPTH: u32 = 400;
    /// Parts of one expression after definitions are filled in.
    pub const PARTS: u64 = 50_000;
    /// Bits of a number in a calculation.
    pub const BITS: u64 = 4096;
    pub const DIGITS: usize = 1300;
    /// Cases are compared with each other, two at a time.
    pub const CASES: usize = 64;
}
