//! Core packages: reading, writing, validating and printing them.
//!
//! `docs/CORE.md` defines the language. A package from an adapter is untrusted
//! input, so use [`read_binary`] or [`read_text`], which validate it. The
//! `decode` and `parse` functions below them check only the form.

pub mod ast;
mod binary;
pub mod facts;
pub mod graph;
mod hash;
pub mod limits;
pub mod listing;
mod ops;
mod parse;
mod print;
mod validate;

pub use binary::{decode, encode};
pub use hash::{canonical, core_hash, hash_of, sources};
pub use ops::Op;
pub use parse::parse;
pub use print::print;
pub use validate::validate;

/// The generated Protocol Buffers types.
#[allow(clippy::all)]
mod proto {
    include!(concat!(env!("OUT_DIR"), "/stemma.core.v1.rs"));

    pub mod facts {
        include!(concat!(env!("OUT_DIR"), "/stemma.facts.v1.rs"));
    }

    pub mod listing {
        include!(concat!(env!("OUT_DIR"), "/stemma.listing.v0.rs"));
    }
}

/// The only package format this version reads and writes.
pub const FORMAT_VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    #[error("not a readable package: {0}")]
    Decode(String),
    #[error("line {line}, column {column}: {message}")]
    Syntax { line: u32, column: u32, message: String },
    #[error("invalid package: {place}: {message}")]
    Invalid { place: String, message: String },
}

/// Reads and validates a binary package.
pub fn read_binary(bytes: &[u8]) -> Result<ast::Package, Error> {
    let package = decode(bytes)?;
    validate(&package)?;
    Ok(package)
}

/// Reads and validates a package in text form.
pub fn read_text(text: &str) -> Result<ast::Package, Error> {
    let package = parse(text)?;
    validate(&package)?;
    Ok(package)
}
