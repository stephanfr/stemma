//! Places in a program that stay valid when only the layout of the source code
//! changes, so that an old answer can point into new code.

use stemma_core::ast::{Package, Program, View};
use stemma_core::sources;

use crate::execute::programs_by_view;

fn find<'a>(package: &'a Package, view: View, instance: &str) -> Option<&'a Program> {
    programs_by_view(package).get(&(instance, view != View::Contract)).copied()
}

/// Where a program refers to an entry of the source map, counted in its
/// canonical form. `view` is that of the program that was checked.
pub fn position(package: &Package, view: View, instance: &str, source: u32) -> Option<usize> {
    sources(find(package, view, instance)?).iter().position(|s| *s == source)
}

/// The entry of the source map at such a position, maybe in another package
/// whose program has the same `core_hash`.
pub fn source(package: &Package, view: View, instance: &str, position: usize) -> Option<u32> {
    sources(find(package, view, instance)?).get(position).copied()
}
