//! Listings: the code a compiler produced, as text for people, with the source
//! line each piece came from. Nothing that decides whether a contract is proved
//! may use them.

use std::collections::HashSet;

use prost::Message;
use sha2::{Digest, Sha256};

use crate::ast::Package;
use crate::proto::listing as p;
use crate::{Error, limits};

/// The only listing format this version reads.
pub const FORMAT_VERSION: u32 = 0;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listing {
    /// What the lines are, such as `LLVM IR`.
    pub code: String,
    pub functions: Vec<Function>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub instance: String,
    /// `None` if the compiler made the function up.
    pub symbol: Option<String>,
    pub name: String,
    pub lines: Vec<Line>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Line {
    pub text: String,
    pub instruction: bool,
    pub source: Option<Source>,
    /// Why there is no source line, or how it was found.
    pub note: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    /// Named as in the package's locations.
    pub file: String,
    pub line: u32,
    /// 0 if unknown.
    pub column: u32,
}

/// Reads a listing and checks that it belongs to the package file.
pub fn read(bytes: &[u8], package: &Package, package_file: &[u8]) -> Result<Listing, Error> {
    let bad = |message: String| Error::Decode(format!("listing: {message}"));
    if bytes.len() > limits::PACKAGE_BYTES {
        return Err(bad("it is too large".into()));
    }
    let listing = p::Listing::decode(bytes).map_err(|e| bad(e.to_string()))?;
    if listing.format_version != FORMAT_VERSION {
        return Err(bad(format!("version {} is not supported", listing.format_version)));
    }
    if listing.package_hash != Sha256::digest(package_file).as_slice() {
        return Err(bad("it was written with another package".into()));
    }
    let symbols: HashSet<&str> = package.symbols.iter().map(|s| s.id.as_str()).collect();
    let files = listing.files;
    let line = |l: p::Line| {
        let source = match l.file {
            0 => None,
            i => {
                let file = files.get(i as usize - 1);
                let file = file.ok_or_else(|| bad(format!("there is no file {i}")))?.clone();
                Some(Source { file, line: l.line, column: l.column })
            }
        };
        let note = (!l.note.is_empty()).then_some(l.note);
        if l.instruction && source.is_none() && note.is_none() {
            return Err(bad(format!("no source line and no reason: {}", l.text)));
        }
        Ok(Line { text: l.text, instruction: l.instruction, source, note })
    };
    let functions = listing.functions.into_iter().map(|f| {
        if !f.symbol.is_empty() && !symbols.contains(f.symbol.as_str()) {
            return Err(bad(format!("there is no symbol {:?}", f.symbol)));
        }
        Ok(Function {
            instance: f.instance,
            symbol: (!f.symbol.is_empty()).then_some(f.symbol),
            name: f.name,
            lines: f.lines.into_iter().map(&line).collect::<Result<_, _>>()?,
        })
    });
    Ok(Listing { code: listing.code, functions: functions.collect::<Result<_, _>>()? })
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &[u8] = include_bytes!("../../../tests/core/sample.core");

    fn listing() -> p::Listing {
        let line = p::Line {
            text: "ret void".into(),
            instruction: true,
            file: 1,
            line: 3,
            column: 0,
            note: String::new(),
        };
        p::Listing {
            format_version: 0,
            package_hash: Sha256::digest(FILE).to_vec(),
            code: "LLVM IR".into(),
            files: vec!["src/all.cpp".into()],
            functions: vec![p::Function {
                instance: "all".into(),
                symbol: "c:@F@all".into(),
                name: "all".into(),
                lines: vec![line],
            }],
        }
    }

    fn read_changed(change: impl FnOnce(&mut p::Listing)) -> Result<Listing, Error> {
        let package = crate::read_text(std::str::from_utf8(FILE).unwrap()).unwrap();
        let mut listing = listing();
        change(&mut listing);
        read(&listing.encode_to_vec(), &package, FILE)
    }

    #[test]
    fn a_listing_must_fit_its_package() {
        let good = read_changed(|_| {}).unwrap();
        let source = good.functions[0].lines[0].source.as_ref().unwrap();
        assert_eq!((source.file.as_str(), source.line), ("src/all.cpp", 3));

        let message = |change: fn(&mut p::Listing)| read_changed(change).unwrap_err().to_string();
        assert!(message(|l| l.format_version = 1).contains("version 1"));
        assert!(message(|l| l.package_hash[0] ^= 1).contains("another package"));
        assert!(message(|l| l.functions[0].symbol = "no".into()).contains("no symbol"));
        assert!(message(|l| l.functions[0].lines[0].file = 2).contains("no file 2"));
        // A line that maps to nothing has to say why.
        assert!(message(|l| l.functions[0].lines[0].file = 0).contains("no reason"));
    }
}
