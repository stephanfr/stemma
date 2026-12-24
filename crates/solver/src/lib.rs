//! Solver bindings. The engine will send its queries through this crate.

/// The version of the Z3 library that is actually loaded, such as `5.5.0.0`.
pub fn z3_version() -> &'static str {
    z3::full_version()
}
