//! Accounts, sessions, workspaces, members and repositories.

use uuid::Uuid;

use crate::history::first_commit;
use crate::{Error, Hash, Result, Role, Store, check_name, invalid};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct User {
    pub id: Uuid,
    pub email: String,
    pub display_name: String,
}

fn user(id: Uuid, email: String, display_name: String) -> User {
    User { id, email, display_name }
}

/// For whoever runs the server. No request from the network leads here.
impl Store {
    /// `password` is the hash, never the password itself.
    pub async fn add_user(&self, email: &str, name: &str, password: &str) -> Result<Uuid> {
        if !email.contains('@') || name.trim().is_empty() {
            return invalid("a user needs an email address and a name");
        }
        let mut tx = self.begin().await?;
        let id: Option<Uuid> = sqlx::query_scalar(
            "INSERT INTO app_user (email, display_name) VALUES ($1, $2)
             ON CONFLICT DO NOTHING RETURNING id",
        )
        .bind(email)
        .bind(name)
        .fetch_optional(&mut *tx)
        .await?;
        let Some(id) = id else { return invalid(format!("{email} has an account already")) };
        sqlx::query("INSERT INTO password (user_id, hash) VALUES ($1, $2)")
            .bind(id)
            .bind(password)
            .execute(&mut *tx)
            .await?;
        tx.commit().await?;
        Ok(id)
    }

    /// Ends all sessions of the user too.
    pub async fn set_password(&self, email: &str, password: &str) -> Result<()> {
        let mut tx = self.begin().await?;
        let id = user_id(&mut tx, email).await?;
        sqlx::query(
            "INSERT INTO password (user_id, hash) VALUES ($1, $2)
             ON CONFLICT (user_id) DO UPDATE SET hash = $2, changed_at = now()",
        )
        .bind(id)
        .bind(password)
        .execute(&mut *tx)
        .await?;
        sqlx::query("DELETE FROM session WHERE user_id = $1").bind(id).execute(&mut *tx).await?;
        Ok(tx.commit().await?)
    }

    /// An account that is not active can do nothing. It stays, since its commits
    /// and approvals do.
    pub async fn set_active(&self, email: &str, active: bool) -> Result<()> {
        let mut tx = self.begin().await?;
        let id = user_id(&mut tx, email).await?;
        sqlx::query("UPDATE app_user SET active = $2 WHERE id = $1")
            .bind(id)
            .bind(active)
            .execute(&mut *tx)
            .await?;
        sqlx::query("DELETE FROM session WHERE user_id = $1").bind(id).execute(&mut *tx).await?;
        Ok(tx.commit().await?)
    }

    /// Creates a workspace with an empty branch `main`.
    pub async fn add_workspace(&self, name: &str, admin: &str) -> Result<()> {
        check_name("workspace", name)?;
        let mut tx = self.begin().await?;
        let user = user_id(&mut tx, admin).await?;
        let id: Option<Uuid> = sqlx::query_scalar(
            "INSERT INTO workspace (name) VALUES ($1) ON CONFLICT DO NOTHING RETURNING id",
        )
        .bind(name)
        .fetch_optional(&mut *tx)
        .await?;
        let Some(id) = id else { return invalid(format!("there is a workspace {name} already")) };
        sqlx::query("INSERT INTO membership VALUES ($1, $2, 'admin')")
            .bind(id)
            .bind(user)
            .execute(&mut *tx)
            .await?;
        first_commit(&mut tx, id, user).await?;
        Ok(tx.commit().await?)
    }
}

async fn user_id(db: &mut sqlx::PgConnection, email: &str) -> Result<Uuid> {
    let id = sqlx::query_scalar("SELECT id FROM app_user WHERE email = $1").bind(email);
    let id = id.fetch_optional(db).await?;
    id.ok_or_else(|| Error::NotFound(format!("{email} has no account")))
}

/// Signing in
impl Store {
    /// The password hash of an active account.
    pub async fn password(&self, email: &str) -> Result<Option<(Uuid, String)>> {
        Ok(sqlx::query_as(
            "SELECT u.id, p.hash FROM app_user u JOIN password p ON p.user_id = u.id
             WHERE u.email = $1 AND u.active",
        )
        .bind(email)
        .fetch_optional(&self.pool)
        .await?)
    }

    /// Starts a session, and forgets those that have expired.
    pub async fn open_session(&self, user: Uuid, token: Hash, hours: i32) -> Result<()> {
        sqlx::query("DELETE FROM session WHERE expires_at < now()").execute(&self.pool).await?;
        sqlx::query(
            "INSERT INTO session (token_hash, user_id, expires_at)
             VALUES ($1, $2, now() + make_interval(hours => $3))",
        )
        .bind(token)
        .bind(user)
        .bind(hours)
        .execute(&self.pool)
        .await?;
        Ok(())
    }

    pub async fn session(&self, token: Hash) -> Result<Option<User>> {
        let row: Option<(Uuid, String, String)> = sqlx::query_as(
            "SELECT u.id, u.email, u.display_name FROM session s JOIN app_user u ON u.id = s.user_id
             WHERE s.token_hash = $1 AND s.expires_at > now() AND u.active",
        )
        .bind(token)
        .fetch_optional(&self.pool)
        .await?;
        Ok(row.map(|(id, email, name)| user(id, email, name)))
    }

    pub async fn close_session(&self, token: Hash) -> Result<()> {
        let close = sqlx::query("DELETE FROM session WHERE token_hash = $1").bind(token);
        close.execute(&self.pool).await?;
        Ok(())
    }
}

/// Workspaces
impl Store {
    pub async fn workspaces(&self, user: Uuid) -> Result<Vec<(String, Role)>> {
        let rows: Vec<(String, String)> = sqlx::query_as(
            "SELECT w.name, m.role FROM membership m JOIN workspace w ON w.id = m.workspace_id
             JOIN app_user u ON u.id = m.user_id WHERE u.id = $1 AND u.active ORDER BY w.name",
        )
        .bind(user)
        .fetch_all(&self.pool)
        .await?;
        rows.into_iter().map(|(name, role)| Ok((name, Role::parse(&role)?))).collect()
    }

    pub async fn members(&self, actor: Uuid, workspace: &str) -> Result<Vec<(User, Role)>> {
        let (mut tx, access) = self.enter(actor, workspace, Role::Viewer).await?;
        let rows: Vec<(Uuid, String, String, String)> = sqlx::query_as(
            "SELECT u.id, u.email, u.display_name, m.role
             FROM membership m JOIN app_user u ON u.id = m.user_id
             WHERE m.workspace_id = $1 ORDER BY u.email",
        )
        .bind(access.workspace)
        .fetch_all(&mut *tx)
        .await?;
        let rows = rows.into_iter();
        rows.map(|(id, email, name, role)| Ok((user(id, email, name), Role::parse(&role)?)))
            .collect()
    }

    /// Adds someone with an account, changes their role, or removes them.
    pub async fn set_member(
        &self,
        user: Uuid,
        workspace: &str,
        email: &str,
        role: Option<Role>,
    ) -> Result<()> {
        let (mut tx, access) = self.enter(user, workspace, Role::Admin).await?;
        // One at a time, or two admins could remove each other.
        sqlx::query("SELECT 1 FROM workspace WHERE id = $1 FOR UPDATE")
            .bind(access.workspace)
            .execute(&mut *tx)
            .await?;
        let member = user_id(&mut tx, email).await?;
        match role {
            Some(role) => {
                sqlx::query(
                    "INSERT INTO membership VALUES ($1, $2, $3)
                     ON CONFLICT (workspace_id, user_id) DO UPDATE SET role = $3",
                )
                .bind(access.workspace)
                .bind(member)
                .bind(role.name())
                .execute(&mut *tx)
                .await?;
            }
            None => {
                sqlx::query("DELETE FROM membership WHERE workspace_id = $1 AND user_id = $2")
                    .bind(access.workspace)
                    .bind(member)
                    .execute(&mut *tx)
                    .await?;
            }
        }
        let admins: i64 = sqlx::query_scalar(
            "SELECT count(*) FROM membership m JOIN app_user u ON u.id = m.user_id
             WHERE m.workspace_id = $1 AND m.role = 'admin' AND u.active",
        )
        .bind(access.workspace)
        .fetch_one(&mut *tx)
        .await?;
        if admins == 0 {
            return invalid("the workspace would be left without an admin");
        }
        Ok(tx.commit().await?)
    }

    pub async fn repos(&self, user: Uuid, workspace: &str) -> Result<Vec<(String, String)>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let rows =
            sqlx::query_as("SELECT name, url FROM repo WHERE workspace_id = $1 ORDER BY name")
                .bind(access.workspace);
        Ok(rows.fetch_all(&mut *tx).await?)
    }

    pub async fn add_repo(&self, user: Uuid, workspace: &str, name: &str, url: &str) -> Result<()> {
        check_name("repository", name)?;
        let (mut tx, access) = self.enter(user, workspace, Role::Admin).await?;
        let added = sqlx::query(
            "INSERT INTO repo (workspace_id, name, url) VALUES ($1, $2, $3) ON CONFLICT DO NOTHING",
        )
        .bind(access.workspace)
        .bind(name)
        .bind(url)
        .execute(&mut *tx)
        .await?;
        if added.rows_affected() == 0 {
            return invalid(format!("there is a repository {name} already"));
        }
        Ok(tx.commit().await?)
    }
}
