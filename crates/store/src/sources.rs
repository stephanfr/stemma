//! Source code, only for reading beside the contracts. No proof looks at it.

use std::collections::{BTreeMap, BTreeSet};

use uuid::Uuid;

use crate::history::{check_revision, repo_id};
use crate::{Result, Role, Store, invalid};

/// The largest file that is kept, in bytes.
pub const FILE_LIMIT: usize = 2 << 20;

/// A revision of a repository for which there is a package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Revision {
    pub repo: String,
    pub revision: String,
    /// When its newest package came, in UTC.
    pub at: String,
}

impl Store {
    /// Keeps files of one revision. A file that is there already is replaced.
    pub async fn add_sources(
        &self,
        user: Uuid,
        workspace: &str,
        repo: &str,
        revision: &str,
        files: &BTreeMap<String, String>,
    ) -> Result<()> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let repo = repo_id(&mut tx, access, repo).await?;
        let revision = check_revision(revision)?;
        for (path, content) in files {
            check_path(path)?;
            if content.len() > FILE_LIMIT || content.contains('\0') {
                return invalid(format!("{path} is too large, or not a text"));
            }
        }
        let (paths, contents): (Vec<&str>, Vec<&str>) =
            files.iter().map(|(p, c)| (p.as_str(), c.as_str())).unzip();
        sqlx::query(
            "INSERT INTO source_file (repo_id, git_sha, path, content, sent_by)
             SELECT $1, $2, path, content, $5 FROM unnest($3::text[], $4::text[]) AS f(path, content)
             ON CONFLICT (repo_id, git_sha, path)
             DO UPDATE SET content = excluded.content, sent_by = $5, sent_at = now()",
        )
        .bind(repo)
        .bind(revision)
        .bind(paths)
        .bind(contents)
        .bind(access.user)
        .execute(&mut *tx)
        .await?;
        Ok(tx.commit().await?)
    }

    /// Those of the files that have been sent, by path.
    pub async fn sources(
        &self,
        user: Uuid,
        workspace: &str,
        repo: &str,
        revision: &str,
        paths: &BTreeSet<String>,
    ) -> Result<BTreeMap<String, String>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let repo = repo_id(&mut tx, access, repo).await?;
        let rows: Vec<(String, String)> = sqlx::query_as(
            "SELECT path, content FROM source_file
             WHERE repo_id = $1 AND git_sha = $2 AND path = ANY($3)",
        )
        .bind(repo)
        .bind(revision)
        .bind(paths.iter().map(String::as_str).collect::<Vec<_>>())
        .fetch_all(&mut *tx)
        .await?;
        Ok(rows.into_iter().collect())
    }

    /// The revisions with a package, the newest first.
    pub async fn revisions(&self, user: Uuid, workspace: &str) -> Result<Vec<Revision>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let rows: Vec<(String, String, String)> = sqlx::query_as(
            "SELECT r.name, p.git_sha,
                    to_char(max(p.ingested_at) AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI')
             FROM package p JOIN repo r ON r.id = p.repo_id WHERE r.workspace_id = $1
             GROUP BY r.name, p.git_sha ORDER BY max(p.ingested_at) DESC, r.name, p.git_sha",
        )
        .bind(access.workspace)
        .fetch_all(&mut *tx)
        .await?;
        let revision = |(repo, revision, at)| Revision { repo, revision, at };
        Ok(rows.into_iter().map(revision).collect())
    }
}

/// Paths are only keys here and never opened. Still, only plain ones.
fn check_path(path: &str) -> Result<()> {
    let plain = |part: &str| !matches!(part, "" | "." | "..");
    if path.len() > 500 || path.contains(['\\', '\0', '\n']) || !path.split('/').all(plain) {
        return invalid(format!("{path:?} is not a path inside a repository"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::check_path;

    #[test]
    fn only_paths_inside_a_repository() {
        for good in ["a.h", "src/a.cpp", "@other/include/vector", "a..b"] {
            assert!(check_path(good).is_ok(), "{good}");
        }
        for bad in ["", "/etc/passwd", "../a", "a/../b", "a//b", "a/", "a\\b", "a\nb"] {
            assert!(check_path(bad).is_err(), "{bad}");
        }
    }
}
