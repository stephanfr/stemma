//! The PostgreSQL store: versioned specs, approvals, packages and proofs.
//!
//! Every function that a user can reach takes that user, and checks the role in
//! the same transaction as the work. Nothing outside has to remember to.

pub mod anchor;
pub mod history;
pub mod items;
pub mod merge;
pub mod people;
pub mod proofs;
pub mod reviews;
pub mod sources;

use sha2::{Digest, Sha256};
use sqlx::migrate::Migrator;
use sqlx::{PgConnection, PgPool, Postgres, Transaction};
use uuid::Uuid;

/// The numbered migrations in `db/migrations`, built into the program.
pub static MIGRATIONS: Migrator = sqlx::migrate!("../../db/migrations");

pub type Hash = [u8; 32];

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn unhex(text: &str) -> Result<Hash> {
    let wrong = || Error::Invalid(format!("{text:?} is not a hash of 64 hexadecimal digits"));
    if text.len() != 64 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(wrong());
    }
    let mut hash = [0; 32];
    for (i, byte) in hash.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).map_err(|_| wrong())?;
    }
    Ok(hash)
}

/// The hash of several parts. Each has its length in front, so that no two
/// different lists look the same.
pub(crate) fn hash_of(parts: &[&[u8]]) -> Hash {
    let mut hash = Sha256::new();
    for part in parts {
        hash.update((part.len() as u64).to_be_bytes());
        hash.update(part);
    }
    hash.finalize().into()
}

#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("the database failed: {0}")]
    Database(#[from] sqlx::Error),
    /// It does not exist, or this user must not know that it does.
    #[error("{0}")]
    NotFound(String),
    #[error("{0}")]
    Forbidden(String),
    #[error("{0}")]
    Invalid(String),
    /// Someone else committed first. Nothing was written.
    #[error("the branch has moved to {} since; update your drafts first", hex(now))]
    Moved { now: Hash },
    /// Both sides changed these. Nothing was written.
    #[error("both sides changed the same items")]
    Conflict(Vec<merge::Conflict>),
}

pub type Result<T> = std::result::Result<T, Error>;

pub(crate) fn invalid<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::Invalid(message.into()))
}

/// Each one can do what those before it can.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    /// Reads.
    Viewer,
    /// Also ingests code, edits, commits and asks for proofs.
    Author,
    Approver,
    /// Also manages members and repositories.
    Admin,
}

impl Role {
    pub const ALL: [Role; 4] = [Role::Viewer, Role::Author, Role::Approver, Role::Admin];

    pub fn name(self) -> &'static str {
        match self {
            Role::Viewer => "viewer",
            Role::Author => "author",
            Role::Approver => "approver",
            Role::Admin => "admin",
        }
    }

    pub fn parse(name: &str) -> Result<Role> {
        let found = Role::ALL.into_iter().find(|r| r.name() == name);
        found.ok_or_else(|| Error::Invalid(format!("there is no role {name:?}")))
    }
}

#[derive(Clone)]
pub struct Store {
    pool: PgPool,
}

/// A workspace that a user may use.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Access {
    pub user: Uuid,
    pub workspace: Uuid,
}

impl Store {
    pub fn new(pool: PgPool) -> Self {
        Store { pool }
    }

    pub async fn connect(url: &str) -> Result<Self> {
        Ok(Store { pool: PgPool::connect(url).await? })
    }

    pub async fn migrate(&self) -> Result<()> {
        MIGRATIONS.run(&self.pool).await.map_err(|e| Error::Database(e.into()))
    }

    pub(crate) async fn begin(&self) -> Result<Transaction<'static, Postgres>> {
        Ok(self.pool.begin().await?)
    }

    /// Starts a transaction for a user who needs at least this role.
    pub(crate) async fn enter(
        &self,
        user: Uuid,
        workspace: &str,
        needed: Role,
    ) -> Result<(Transaction<'static, Postgres>, Access)> {
        let mut tx = self.begin().await?;
        let access = access(&mut tx, user, workspace, needed).await?;
        Ok((tx, access))
    }
}

async fn access(
    db: &mut PgConnection,
    user: Uuid,
    workspace: &str,
    needed: Role,
) -> Result<Access> {
    let found: Option<(Uuid, String)> = sqlx::query_as(
        "SELECT w.id, m.role FROM workspace w
         JOIN membership m ON m.workspace_id = w.id
         JOIN app_user u ON u.id = m.user_id
         WHERE w.name = $1 AND u.id = $2 AND u.active",
    )
    .bind(workspace)
    .bind(user)
    .fetch_optional(db)
    .await?;
    let Some((id, role)) = found else {
        let message = format!("there is no workspace {workspace:?}, or you are not a member");
        return Err(Error::NotFound(message));
    };
    let role = Role::parse(&role)?;
    if role < needed {
        let message = format!("this needs the role {}, and you are {}", needed.name(), role.name());
        return Err(Error::Forbidden(message));
    }
    Ok(Access { user, workspace: id })
}

/// Names of workspaces, repositories, branches and chapters, which become parts
/// of addresses and file names.
pub(crate) fn check_name(what: &str, name: &str) -> Result<()> {
    let allowed = |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.');
    let starts = name.starts_with(|c: char| c.is_ascii_alphanumeric());
    if !starts || name.len() > 100 || !name.chars().all(allowed) {
        return invalid(format!(
            "{name:?} cannot be the name of a {what}: use letters, digits, `-`, `_` and `.`, \
             starting with a letter or digit"
        ));
    }
    Ok(())
}
