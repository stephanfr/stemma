//! Packages, approvals, proofs and the queue of proofs to do.

use std::collections::{HashMap, HashSet};

use serde_json::Value as Json;
use sha2::{Digest, Sha256};
use sqlx::PgConnection;
use stemma_core::ast::{Package, SymbolKind};
use stemma_core::core_hash;
use uuid::Uuid;

use crate::history::{Code, branch, check_revision, head_state, repo_id};
use crate::items::{self, Body, State};
use crate::{Error, Hash, Result, Role, Store, invalid, unhex};

type Db = PgConnection;

/// How often a job may be started. One that stops its worker each time would
/// otherwise go round forever.
pub const ATTEMPTS: i32 = 3;

/// A package without its content.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stored {
    pub hash: Hash,
    pub repo: String,
    pub revision: String,
    pub language: String,
}

/// Packages
impl Store {
    /// Stores a package that an adapter wrote. The revision is the one that the
    /// package names.
    pub async fn add_package(
        &self,
        user: Uuid,
        workspace: &str,
        repo: &str,
        content: &[u8],
    ) -> Result<Stored> {
        // Before the package is looked at, which takes a while.
        let (tx, _) = self.enter(user, workspace, Role::Author).await?;
        drop(tx);
        let package = stemma_core::read_binary(content);
        let package = package.map_err(|e| Error::Invalid(e.to_string()))?;
        let revision = check_revision(&package.header.revision)?;
        let hash: Hash = Sha256::digest(content).into();

        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let repo_id = repo_id(&mut tx, access, repo).await?;
        let language = package.header.language.clone();
        let config = package.header.build_config_hash;
        sqlx::query(
            "INSERT INTO package (repo_id, git_sha, language, config, hash, content, ingested_by)
             VALUES ($1, $2, $3, $4, $5, $6, $7)
             ON CONFLICT (repo_id, git_sha, language, config, hash)
             DO UPDATE SET ingested_at = now(), ingested_by = $7",
        )
        .bind(repo_id)
        .bind(&revision)
        .bind(&language)
        .bind(config)
        .bind(hash)
        .bind(content)
        .bind(access.user)
        .execute(&mut *tx)
        .await?;
        write_symbols(&mut tx, repo_id, &revision, &package).await?;
        tx.commit().await?;
        Ok(Stored { hash, repo: repo.into(), revision, language })
    }

    /// The packages of the code that the newest commit of a branch is about.
    pub async fn packages(&self, user: Uuid, workspace: &str, name: &str) -> Result<Vec<Stored>> {
        let code = self.code(user, workspace, name).await?;
        self.packages_of(user, workspace, &code).await
    }

    /// The newest packages for these revisions.
    pub async fn packages_of(
        &self,
        user: Uuid,
        workspace: &str,
        code: &Code,
    ) -> Result<Vec<Stored>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let (repos, revisions): (Vec<&str>, Vec<&str>) =
            code.iter().map(|(repo, revision)| (repo.as_str(), revision.as_str())).unzip();
        let rows: Vec<(Hash, String, String, String)> = sqlx::query_as(
            "SELECT DISTINCT ON (r.name, p.language, p.config) p.hash, r.name, p.git_sha, p.language
             FROM unnest($2::text[], $3::text[]) AS wanted(name, git_sha)
             JOIN repo r ON r.name = wanted.name AND r.workspace_id = $1
             JOIN package p ON p.repo_id = r.id AND p.git_sha = wanted.git_sha
             ORDER BY r.name, p.language, p.config, p.ingested_at DESC, p.hash",
        )
        .bind(access.workspace)
        .bind(repos)
        .bind(revisions)
        .fetch_all(&mut *tx)
        .await?;
        let stored = |(hash, repo, revision, language)| Stored { hash, repo, revision, language };
        Ok(rows.into_iter().map(stored).collect())
    }

    /// For the server and its workers.
    pub async fn package(&self, hash: Hash) -> Result<Option<Vec<u8>>> {
        let content = sqlx::query_scalar("SELECT content FROM package WHERE hash = $1 LIMIT 1");
        Ok(content.bind(hash).fetch_optional(&self.pool).await?)
    }
}

async fn write_symbols(db: &mut Db, repo: Uuid, revision: &str, package: &Package) -> Result<()> {
    let (language, config) = (&package.header.language, package.header.build_config_hash);
    sqlx::query(
        "DELETE FROM symbol WHERE repo_id = $1 AND git_sha = $2 AND config = $3 AND language = $4",
    )
    .bind(repo)
    .bind(revision)
    .bind(config)
    .bind(language)
    .execute(&mut *db)
    .await?;
    let mut programs: HashMap<&str, HashMap<&str, _>> = HashMap::new();
    for p in &package.programs {
        // Where a function has two programs, the one for contracts comes last.
        programs.entry(&p.symbol).or_default().insert(&p.instance, p);
    }
    #[derive(Default)]
    struct Columns {
        id: Vec<String>,
        instance: Vec<String>,
        kind: Vec<&'static str>,
        file: Vec<String>,
        begin: Vec<i32>,
        end: Vec<i32>,
        source: Vec<Vec<u8>>,
        core: Vec<Option<Vec<u8>>>,
        build: Vec<Option<Vec<u8>>>,
    }
    let mut rows = Columns::default();
    for s in &package.symbols {
        let mut instances: Vec<Option<_>> =
            programs.get(s.id.as_str()).into_iter().flatten().map(|(_, p)| Some(*p)).collect();
        if instances.is_empty() {
            instances.push(None);
        }
        for program in instances {
            rows.id.push(s.id.clone());
            rows.instance.push(program.map_or(String::new(), |p| p.instance.clone()));
            rows.kind.push(match s.kind {
                SymbolKind::Function => "function",
                SymbolKind::Type => "type",
                SymbolKind::Field => "field",
                SymbolKind::Global => "global",
                SymbolKind::Loop => "loop",
            });
            rows.file.push(s.location.file.clone());
            rows.begin.push(i32::try_from(s.location.begin.line).unwrap_or(i32::MAX));
            rows.end.push(i32::try_from(s.location.end.line).unwrap_or(i32::MAX));
            rows.source.push(s.source_hash.to_vec());
            rows.core.push(program.map(|p| core_hash(package, p).to_vec()));
            rows.build.push(program.and_then(|p| p.build_hash).map(|h| h.to_vec()));
        }
    }
    sqlx::query(
        "INSERT INTO symbol (repo_id, git_sha, config, language, symbol_id, instance_id, kind,
                             file, begin_line, end_line, source_hash, core_hash, build_hash)
         SELECT $1, $2, $3, $4, * FROM unnest($5::text[], $6::text[], $7::text[], $8::text[],
           $9::int[], $10::int[], $11::bytea[], $12::bytea[], $13::bytea[])",
    )
    .bind(repo)
    .bind(revision)
    .bind(config)
    .bind(language)
    .bind(rows.id)
    .bind(rows.instance)
    .bind(rows.kind)
    .bind(rows.file)
    .bind(rows.begin)
    .bind(rows.end)
    .bind(rows.source)
    .bind(rows.core)
    .bind(rows.build)
    .execute(db)
    .await?;
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Approval {
    pub item: Uuid,
    pub approver: Uuid,
    /// The approver's name.
    pub by: String,
    pub at: String,
    /// The approver also wrote the item or a definition it uses. Reports say so.
    pub own: bool,
}

/// What people have said about the items of a branch as they are now.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Approvals {
    pub current: Vec<Approval>,
    /// Approved once, but the item or something it uses has changed since.
    pub lapsed: HashSet<Uuid>,
    /// Approved, but the prose beside it has changed since. For review only.
    pub reworded: HashSet<Uuid>,
}

/// Approvals
impl Store {
    /// Approves definitions and contracts. `closure` is what the approver has
    /// seen; if anything in it has changed, nothing is written.
    pub async fn approve(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        wanted: &[(Uuid, Hash)],
    ) -> Result<()> {
        let (mut tx, access) = self.enter(user, workspace, Role::Approver).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let state = head_state(&mut tx, branch.id).await?;
        let closures = items::closures(&items::formals(&state)?)?;
        for (item, seen) in wanted {
            let Some(now) = closures.get(item) else {
                let message = format!("there is no definition or contract {item} on {name}");
                return Err(Error::NotFound(message));
            };
            if matches!(state[item].body, Body::Loop(_)) {
                return invalid("what is claimed about a loop is proved and needs no approval");
            }
            if now.hash != *seen {
                let name = state[item].body.name();
                return invalid(format!("{name} has changed since you looked at it"));
            }
            sqlx::query(
                "INSERT INTO approval (closure_hash, item_id, approver_id) VALUES ($1, $2, $3)
                 ON CONFLICT (closure_hash, item_id, approver_id)
                 DO UPDATE SET approved_at = now(), revoked_at = NULL
                 WHERE approval.revoked_at IS NOT NULL",
            )
            .bind(now.hash)
            .bind(item)
            .bind(access.user)
            .execute(&mut *tx)
            .await?;
        }
        Ok(tx.commit().await?)
    }

    /// Withdraws the user's own approvals of an item, whatever they were for.
    pub async fn withdraw(&self, user: Uuid, workspace: &str, item: Uuid) -> Result<u64> {
        let (mut tx, access) = self.enter(user, workspace, Role::Approver).await?;
        let done = sqlx::query(
            "UPDATE approval SET revoked_at = now() FROM item
             WHERE item.id = approval.item_id AND item.workspace_id = $1
               AND approval.item_id = $2 AND approver_id = $3 AND revoked_at IS NULL",
        )
        .bind(access.workspace)
        .bind(item)
        .bind(access.user)
        .execute(&mut *tx)
        .await?;
        tx.commit().await?;
        Ok(done.rows_affected())
    }

    pub async fn approvals(&self, user: Uuid, workspace: &str, name: &str) -> Result<Approvals> {
        let state = self.head(user, workspace, name).await?.state;
        self.approvals_of(user, workspace, &state).await
    }

    /// The same for any state, such as one with drafts in it.
    pub async fn approvals_of(
        &self,
        user: Uuid,
        workspace: &str,
        state: &State,
    ) -> Result<Approvals> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let closures = items::closures(&items::formals(state)?)?;
        let ids: Vec<Uuid> = closures.keys().copied().collect();
        let rows: Vec<(Uuid, Hash, Uuid, String, String)> = sqlx::query_as(
            "SELECT a.item_id, a.closure_hash, a.approver_id, u.display_name,
                    to_char(a.approved_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI')
             FROM approval a JOIN app_user u ON u.id = a.approver_id
             JOIN item i ON i.id = a.item_id AND i.workspace_id = $2
             WHERE a.item_id = ANY($1) AND a.revoked_at IS NULL
             ORDER BY a.approved_at, u.display_name",
        )
        .bind(&ids)
        .bind(access.workspace)
        .fetch_all(&mut *tx)
        .await?;

        let authors = authors(&mut tx, state).await?;
        let mut all = Approvals::default();
        for (item, closure, approver, by, at) in rows {
            let now = &closures[&item];
            if now.hash != closure {
                all.lapsed.insert(item);
                continue;
            }
            let parts = std::iter::once(&item).chain(&now.definitions);
            let own = parts.filter_map(|i| authors.get(i)).any(|a| a.contains(&approver));
            all.current.push(Approval { item, approver, by, at, own });
        }
        all.current.iter().for_each(|a| {
            all.lapsed.remove(&a.item);
        });
        all.reworded = reworded(&mut tx, state, &closures).await?;
        Ok(all)
    }
}

/// Who wrote the present version of each item. A merge only passes on what
/// others wrote, unless nobody else did.
pub(crate) async fn authors(db: &mut Db, state: &State) -> Result<HashMap<Uuid, HashSet<Uuid>>> {
    let (ids, hashes): (Vec<Uuid>, Vec<Hash>) = state.iter().map(|(id, v)| (*id, v.hash)).unzip();
    let rows: Vec<(Uuid, Uuid, bool)> = sqlx::query_as(
        "SELECT DISTINCT c.item_id, s.author_id, s.parent2 IS NOT NULL
         FROM unnest($1::uuid[], $2::bytea[]) AS now(item_id, version_hash)
         JOIN change c USING (item_id, version_hash) JOIN spec_commit s ON s.id = c.commit_id",
    )
    .bind(ids)
    .bind(hashes)
    .fetch_all(db)
    .await?;
    let mut authors: HashMap<Uuid, HashSet<Uuid>> = HashMap::new();
    for (item, author, _) in rows.iter().filter(|r| !r.2) {
        authors.entry(*item).or_default().insert(*author);
    }
    let written: HashSet<Uuid> = authors.keys().copied().collect();
    for (item, author, _) in rows.iter().filter(|r| !written.contains(&r.0)) {
        authors.entry(*item).or_default().insert(*author);
    }
    Ok(authors)
}

/// The approved items beside which the prose has changed since.
async fn reworded(
    db: &mut Db,
    state: &State,
    closures: &HashMap<Uuid, items::Closure>,
) -> Result<HashSet<Uuid>> {
    // Each formal item with the prose just before and after its block.
    let (mut item_ids, mut proses, mut versions) = (vec![], vec![], vec![]);
    for (_, chapter) in items::chapters(state) {
        for (i, part) in chapter.parts.iter().enumerate() {
            let items::Part::Formal { items, .. } = part else { continue };
            let beside = [i.checked_sub(1), Some(i + 1)].into_iter().flatten();
            for beside in beside.filter_map(|i| chapter.parts.get(i)) {
                let items::Part::Prose(prose) = beside else { continue };
                for (_, item) in items {
                    item_ids.push(*item);
                    proses.push(*prose);
                    versions.push(state[prose].hash);
                }
            }
        }
    }
    let (closure_items, closure_hashes): (Vec<Uuid>, Vec<Hash>) =
        closures.iter().map(|(id, c)| (*id, c.hash)).unzip();
    let rows: Vec<Uuid> = sqlx::query_scalar(
        "SELECT near.item_id
         FROM unnest($1::uuid[], $2::uuid[], $3::bytea[]) AS near(item_id, prose_id, version_hash)
         JOIN unnest($4::uuid[], $5::bytea[]) AS now(item_id, closure_hash)
           ON now.item_id = near.item_id
         JOIN change c ON c.item_id = near.prose_id AND c.version_hash = near.version_hash
         JOIN spec_commit s ON s.id = c.commit_id
         GROUP BY near.item_id, now.closure_hash, near.prose_id
         HAVING min(s.created_at) > (
           SELECT max(a.approved_at) FROM approval a
           WHERE a.item_id = near.item_id AND a.closure_hash = now.closure_hash
             AND a.revoked_at IS NULL)",
    )
    .bind(item_ids)
    .bind(proses)
    .bind(versions)
    .bind(closure_items)
    .bind(closure_hashes)
    .fetch_all(db)
    .await?;
    Ok(rows.into_iter().collect())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Proved,
    Refuted,
    Unknown,
    Unsupported,
}

impl Status {
    pub fn name(self) -> &'static str {
        match self {
            Status::Proved => "proved",
            Status::Refuted => "refuted",
            Status::Unknown => "unknown",
            Status::Unsupported => "unsupported",
        }
    }

    pub fn parse(name: &str) -> Result<Status> {
        let all = [Status::Proved, Status::Refuted, Status::Unknown, Status::Unsupported];
        let found = all.into_iter().find(|s| s.name() == name);
        found.ok_or_else(|| Error::Invalid(format!("there is no status {name:?}")))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Proof {
    pub status: Status,
    /// What the checker said, in the format of `crates/worker`.
    pub detail: Json,
    pub solver: String,
}

/// A function that a proof is about.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Subject {
    pub repo: String,
    pub language: String,
    pub symbol: String,
    pub instance: String,
}

/// A proof that someone wants.
#[derive(Debug, Clone, PartialEq)]
pub struct Job {
    pub key: Hash,
    pub property: String,
    pub subject: Subject,
    /// The contracts that it can use: function, item and closure.
    pub contracts: Vec<(String, Uuid, Hash)>,
    /// What the worker needs to know.
    pub request: Json,
}

/// A job that a worker has claimed.
#[derive(Debug, Clone, PartialEq)]
pub struct Claim {
    pub key: Hash,
    pub request: Json,
}

/// Proofs
impl Store {
    pub async fn proofs(&self, keys: &[Hash]) -> Result<HashMap<Hash, Proof>> {
        let rows: Vec<(Hash, String, Option<String>, String)> = sqlx::query_as(
            "SELECT query_key, status, counterexample::text, solver FROM proof
             WHERE query_key = ANY($1)",
        )
        .bind(keys)
        .fetch_all(&self.pool)
        .await?;
        let proof = |(key, status, detail, solver): (_, String, Option<String>, _)| {
            let detail = detail.and_then(|d| serde_json::from_str(&d).ok()).unwrap_or(Json::Null);
            Ok((key, Proof { status: Status::parse(&status)?, detail, solver }))
        };
        rows.into_iter().map(proof).collect()
    }

    /// The keys among these that are waiting or being worked on.
    pub async fn queued(&self, keys: &[Hash]) -> Result<HashSet<Hash>> {
        let rows = sqlx::query_scalar("SELECT query_key FROM proof_job WHERE query_key = ANY($1)");
        Ok(rows.bind(keys).fetch_all(&self.pool).await?.into_iter().collect())
    }

    /// Queues what is not known yet. With `again`, also what stayed unknown.
    /// Returns how many jobs are new.
    pub async fn enqueue(
        &self,
        user: Uuid,
        workspace: &str,
        jobs: &[Job],
        again: bool,
    ) -> Result<u64> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let mut added = 0;
        // In one order everywhere, so that two callers cannot block each other.
        let mut jobs: Vec<&Job> = jobs.iter().collect();
        jobs.sort_by_key(|j| j.key);
        for job in jobs {
            let repo = repo_id(&mut tx, access, &job.subject.repo).await?;
            let known: Option<String> =
                sqlx::query_scalar("SELECT status FROM proof WHERE query_key = $1")
                    .bind(job.key)
                    .fetch_optional(&mut *tx)
                    .await?;
            if let Some(status) = &known {
                // Another function with the same code may have brought it.
                link(&mut tx, job, repo).await?;
                if status != "unknown" || !again {
                    continue;
                }
            }
            let contracts: Vec<Json> = job
                .contracts
                .iter()
                .map(|(f, item, closure)| {
                    serde_json::json!([f, item.to_string(), crate::hex(closure)])
                })
                .collect();
            let mut request = job.request.clone();
            request["property"] = job.property.as_str().into();
            request["subject"] = serde_json::json!({
                "repo": repo.to_string(),
                "language": job.subject.language,
                "symbol": job.subject.symbol,
                "instance": job.subject.instance,
            });
            request["contracts"] = contracts.into();
            let done = sqlx::query(
                "INSERT INTO proof_job (query_key, request, requested_by)
                 VALUES ($1, $2::text::jsonb, $3) ON CONFLICT DO NOTHING",
            )
            .bind(job.key)
            .bind(request.to_string())
            .bind(access.user)
            .execute(&mut *tx)
            .await?;
            added += done.rows_affected();
        }
        tx.commit().await?;
        Ok(added)
    }
}

/// Records that a known proof covers this function too, and rests on these
/// contracts.
async fn link(db: &mut Db, job: &Job, repo: Uuid) -> Result<()> {
    let detail: Option<String> =
        sqlx::query_scalar("SELECT counterexample::text FROM proof WHERE query_key = $1")
            .bind(job.key)
            .fetch_one(&mut *db)
            .await?;
    let detail: Json = detail.and_then(|d| serde_json::from_str(&d).ok()).unwrap_or(Json::Null);
    sqlx::query("INSERT INTO proof_subject VALUES ($1, $2, $3, $4, $5) ON CONFLICT DO NOTHING")
        .bind(job.key)
        .bind(repo)
        .bind(&job.subject.language)
        .bind(&job.subject.symbol)
        .bind(&job.subject.instance)
        .execute(&mut *db)
        .await?;
    write_basis(db, job.key, &job.subject.instance, &job.contracts, &detail).await
}

async fn write_basis(
    db: &mut Db,
    key: Hash,
    instance: &str,
    contracts: &[(String, Uuid, Hash)],
    detail: &Json,
) -> Result<()> {
    let relied = |name: &str| {
        name == instance
            || detail["relies_on"].as_array().is_some_and(|a| a.iter().any(|v| v == name))
    };
    for (_, item, closure) in contracts.iter().filter(|(name, _, _)| relied(name)) {
        sqlx::query("INSERT INTO proof_basis VALUES ($1, $2, $3) ON CONFLICT DO NOTHING")
            .bind(key)
            .bind(item)
            .bind(closure)
            .execute(&mut *db)
            .await?;
    }
    Ok(())
}

/// For workers. The server lets nobody else in here.
impl Store {
    /// Takes the oldest free job that this engine can do. A job is free if
    /// nobody has it, or if whoever had it has not been heard of in time.
    pub async fn claim(&self, worker: &str, engine: &str, seconds: i32) -> Result<Option<Claim>> {
        loop {
            let mut tx = self.begin().await?;
            let found: Option<(Hash, String, i32)> = sqlx::query_as(
                "SELECT query_key, request::text, attempts FROM proof_job
                 WHERE (lease_until IS NULL OR lease_until < now()) AND request->>'engine' = $1
                 ORDER BY created_at, query_key LIMIT 1 FOR UPDATE SKIP LOCKED",
            )
            .bind(engine)
            .fetch_optional(&mut *tx)
            .await?;
            let Some((key, request, attempts)) = found else { return Ok(None) };
            let request: Json = serde_json::from_str(&request)
                .map_err(|_| Error::Invalid("a job in the queue cannot be read".into()))?;
            if attempts >= ATTEMPTS {
                let reason = format!("the worker stopped {attempts} times without an answer");
                let proof = Proof {
                    status: Status::Unknown,
                    detail: serde_json::json!({ "reason": reason }),
                    solver: "none".into(),
                };
                record(&mut tx, key, &request, &proof, 0).await?;
                tx.commit().await?;
                continue;
            }
            sqlx::query(
                "UPDATE proof_job SET worker = $2, attempts = attempts + 1,
                   lease_until = now() + make_interval(secs => $3) WHERE query_key = $1",
            )
            .bind(key)
            .bind(worker)
            .bind(f64::from(seconds))
            .execute(&mut *tx)
            .await?;
            tx.commit().await?;
            return Ok(Some(Claim { key, request }));
        }
    }

    /// Keeps a job. `false` if another worker has it by now.
    pub async fn renew(&self, worker: &str, key: Hash, seconds: i32) -> Result<bool> {
        let done = sqlx::query(
            "UPDATE proof_job SET lease_until = now() + make_interval(secs => $3)
             WHERE query_key = $1 AND worker = $2",
        )
        .bind(key)
        .bind(worker)
        .bind(f64::from(seconds))
        .execute(&self.pool)
        .await?;
        Ok(done.rows_affected() > 0)
    }

    /// Gives a job back without an answer. The attempt still counts.
    pub async fn release(&self, worker: &str, key: Hash) -> Result<()> {
        sqlx::query(
            "UPDATE proof_job SET worker = NULL, lease_until = NULL
             WHERE query_key = $1 AND worker = $2",
        )
        .bind(key)
        .bind(worker)
        .execute(&self.pool)
        .await?;
        Ok(())
    }

    /// Records an answer and takes the job off the queue. Refused if the job
    /// has gone to another worker.
    pub async fn finish(&self, worker: &str, key: Hash, proof: &Proof, millis: i32) -> Result<()> {
        let mut tx = self.begin().await?;
        let request: Option<String> = sqlx::query_scalar(
            "SELECT request::text FROM proof_job WHERE query_key = $1 AND worker = $2 FOR UPDATE",
        )
        .bind(key)
        .bind(worker)
        .fetch_optional(&mut *tx)
        .await?;
        let Some(request) = request else {
            return Err(Error::NotFound("this worker does not have the job (any more)".into()));
        };
        let request: Json = serde_json::from_str(&request)
            .map_err(|_| Error::Invalid("a job in the queue cannot be read".into()))?;
        record(&mut tx, key, &request, proof, millis).await?;
        Ok(tx.commit().await?)
    }
}

async fn record(db: &mut Db, key: Hash, request: &Json, proof: &Proof, millis: i32) -> Result<()> {
    let broken = || Error::Invalid("a job in the queue cannot be read".into());
    let text = |value: &Json| value.as_str().map(String::from).ok_or_else(broken);
    // An answer replaces only a missing one.
    sqlx::query(
        "INSERT INTO proof (query_key, property, status, counterexample, solver, duration_ms)
         VALUES ($1, $2, $3, $4::text::jsonb, $5, $6)
         ON CONFLICT (query_key) DO UPDATE
           SET status = $3, counterexample = $4::text::jsonb, solver = $5, duration_ms = $6,
               checked_at = now()
           WHERE proof.status = 'unknown'",
    )
    .bind(key)
    .bind(text(&request["property"])?)
    .bind(proof.status.name())
    .bind(proof.detail.to_string())
    .bind(&proof.solver)
    .bind(millis)
    .execute(&mut *db)
    .await?;
    let subject = &request["subject"];
    let instance = text(&subject["instance"])?;
    sqlx::query("INSERT INTO proof_subject VALUES ($1, $2, $3, $4, $5) ON CONFLICT DO NOTHING")
        .bind(key)
        .bind(Uuid::parse_str(&text(&subject["repo"])?).map_err(|_| broken())?)
        .bind(text(&subject["language"])?)
        .bind(text(&subject["symbol"])?)
        .bind(&instance)
        .execute(&mut *db)
        .await?;
    let mut contracts = vec![];
    for c in request["contracts"].as_array().ok_or_else(broken)? {
        let item = Uuid::parse_str(&text(&c[1])?).map_err(|_| broken())?;
        contracts.push((text(&c[0])?, item, unhex(&text(&c[2])?)?));
    }
    write_basis(db, key, &instance, &contracts, &proof.detail).await?;
    sqlx::query("DELETE FROM proof_job WHERE query_key = $1").bind(key).execute(db).await?;
    Ok(())
}
