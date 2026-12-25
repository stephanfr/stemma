//! Facts files: what a release build may rely on. `docs/FACTS.md` defines them.

use std::collections::HashSet;

use prost::Message;

use crate::Error;
use crate::ast::Hash;
use crate::proto::facts as p;

/// The only facts format this version reads and writes.
pub const FORMAT_VERSION: u32 = 1;

pub use p::{Call, Caller, Code, Copy, Facts, Never};

pub fn encode(facts: &Facts) -> Vec<u8> {
    facts.encode_to_vec()
}

/// Reads a file that an adapter has filled in.
pub fn read(bytes: &[u8]) -> Result<Facts, Error> {
    let facts = Facts::decode(bytes).map_err(|e| Error::Decode(e.to_string()))?;
    let wrong = |message: &str| {
        Err(Error::Invalid { place: "the facts file".into(), message: message.into() })
    };
    if facts.format_version != FORMAT_VERSION {
        return wrong("it has another format version");
    }
    let hash = |bytes: &[u8]| Hash::try_from(bytes).is_ok();
    if !facts.code.iter().all(|c| hash(&c.build_hash)) {
        return wrong("a function has no build hash");
    }
    let code = |n: u32| n >= 1 && n as usize <= facts.code.len();
    let mut names = HashSet::new();
    for (i, copy) in facts.copies.iter().enumerate() {
        // Only earlier ones, so there is no circle.
        let calls = |c: &Call| c.copy >= 1 && c.copy as usize <= i;
        if !code(copy.code) || !copy.calls.iter().all(calls) {
            return wrong("a copy refers to something that is not there");
        }
        if !hash(&copy.build_hash) || copy.name.is_empty() || !names.insert(&copy.name) {
            return wrong("a copy has no name of its own, or no hash");
        }
    }
    for caller in &facts.callers {
        let calls = |c: &Call| c.copy >= 1 && c.copy as usize <= facts.copies.len();
        if !caller.relies_on.contains(&caller.code)
            || !caller.relies_on.iter().all(|n| code(*n))
            || !caller.calls.iter().all(calls)
        {
            return wrong("a caller refers to something that is not there");
        }
        if !hash(&caller.changed_hash) {
            return wrong("a caller has no hash");
        }
    }
    Ok(facts)
}
