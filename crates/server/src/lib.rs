//! The server: it owns the database, knows who is asking, and hands out proofs
//! to do. It never starts a solver itself.

pub mod api;
pub mod auth;
mod page;
pub mod project;
pub mod report;
