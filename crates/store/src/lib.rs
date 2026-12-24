//! The PostgreSQL store. For now, only its schema.

pub mod anchor;

use sqlx::migrate::Migrator;

/// The numbered migrations in `db/migrations`, built into the program.
pub static MIGRATIONS: Migrator = sqlx::migrate!("../../db/migrations");
