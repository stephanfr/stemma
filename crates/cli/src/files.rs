//! Reading packages and listings from local files.

use std::path::Path;

use stemma_core::ast::Package;
use stemma_core::listing::{self, Listing};

use crate::Result;

pub fn bytes(path: &Path) -> Result<Vec<u8>> {
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()).into())
}

/// Reads and validates a package. Text files end in `.core`. Returns the
/// file's bytes too.
pub fn package(path: &Path) -> Result<(Package, Vec<u8>)> {
    let bytes = bytes(path)?;
    let package = match path.extension().is_some_and(|extension| extension == "core") {
        true => stemma_core::read_text(std::str::from_utf8(&bytes)?),
        false => stemma_core::read_binary(&bytes),
    };
    Ok((package.map_err(|e| format!("{}: {e}", path.display()))?, bytes))
}

pub fn listing(path: &Path, package_path: &Path) -> Result<(Package, Listing)> {
    let (package, package_bytes) = package(package_path)?;
    let listing = listing::read(&bytes(path)?, &package, &package_bytes)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((package, listing))
}
