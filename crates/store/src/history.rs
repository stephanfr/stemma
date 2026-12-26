//! Drafts, commits, branches and merges.
//!
//! Versions, commits and changes are only ever added. A branch moves in one
//! transaction, and only from the commit that its author has seen.

use std::collections::{BTreeMap, HashSet};

use sqlx::PgConnection;
use uuid::Uuid;

use crate::items::{self, Body, Formal, State, Version};
use crate::merge::{self, Choices, Conflict, Side};
use crate::{Access, Error, Hash, Result, Role, Store, check_name, hash_of, hex, invalid, unhex};

/// The git revision of each repository, by name.
pub type Code = BTreeMap<String, String>;

#[derive(Debug, Clone)]
pub struct Commit {
    pub id: Hash,
    pub parents: Vec<Hash>,
    /// Name and email address.
    pub author: (String, String),
    /// In UTC, such as `2026-12-25 08:30:00`.
    pub created: String,
    pub message: String,
    pub code: Code,
}

/// An item that two states do not share.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Change {
    pub item: Uuid,
    pub old: Option<Version>,
    pub new: Option<Version>,
}

/// Someone else is working on an item. The name is the committed one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Notice {
    pub item: Uuid,
    pub kind: &'static str,
    pub name: String,
    pub by: String,
    pub at: String,
}

/// What a merge would do.
#[derive(Debug, Clone)]
pub struct Preview {
    /// The commit it would be added to.
    pub commit: Hash,
    /// Without those in conflict.
    pub changes: Vec<Change>,
    pub conflicts: Vec<Conflict>,
    /// The revisions of code that would come with it.
    pub code: Code,
}

/// The newest state of a branch.
#[derive(Debug, Clone)]
pub struct Head {
    pub commit: Hash,
    pub state: State,
}

type Db = PgConnection;

/// Reading
impl Store {
    pub async fn branches(&self, user: Uuid, workspace: &str) -> Result<Vec<(String, Hash)>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let all = "SELECT name, commit_id FROM branch WHERE workspace_id = $1 ORDER BY name";
        Ok(sqlx::query_as(all).bind(access.workspace).fetch_all(&mut *tx).await?)
    }

    pub async fn head(&self, user: Uuid, workspace: &str, name: &str) -> Result<Head> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        // Shared, so that the branch and its state belong together.
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        Ok(Head { commit: branch.commit, state: head_state(&mut tx, branch.id).await? })
    }

    /// The newest commits first.
    pub async fn log(&self, user: Uuid, workspace: &str, name: &str) -> Result<Vec<Commit>> {
        type Row = (Hash, Option<Hash>, Option<Hash>, String, String, String, String, Hash);
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let rows: Vec<Row> = sqlx::query_as(
            "WITH RECURSIVE line(id, depth) AS (
               SELECT $1::bytea, 0
               UNION ALL
               SELECT c.parent1, depth + 1 FROM line JOIN spec_commit c ON c.id = line.id
               WHERE c.parent1 IS NOT NULL
             )
             SELECT c.id, c.parent1, c.parent2, u.display_name, u.email,
                    to_char(c.created_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI:SS'),
                    c.message, c.snapshot_id
             FROM line JOIN spec_commit c ON c.id = line.id JOIN app_user u ON u.id = c.author_id
             ORDER BY depth",
        )
        .bind(branch.commit)
        .fetch_all(&mut *tx)
        .await?;
        let mut commits = vec![];
        for (id, one, two, name, email, created, message, snapshot) in rows {
            commits.push(Commit {
                id,
                parents: one.into_iter().chain(two).collect(),
                author: (name, email),
                created,
                message,
                code: code_of(&mut tx, snapshot).await?,
            });
        }
        Ok(commits)
    }

    /// What changed between two commits or branches.
    pub async fn diff(
        &self,
        user: Uuid,
        workspace: &str,
        old: &str,
        new: &str,
    ) -> Result<Vec<Change>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let (old, new) = (find(&mut tx, access, old).await?, find(&mut tx, access, new).await?);
        Ok(changes(&state_at(&mut tx, old).await?, &state_at(&mut tx, new).await?))
    }

    /// The code that the newest commit of a branch is about.
    pub async fn code(&self, user: Uuid, workspace: &str, name: &str) -> Result<Code> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let snapshot = snapshot_of(&mut tx, branch.commit).await?;
        code_of(&mut tx, snapshot).await
    }

    /// Whether the table `head` says the same as the history it comes from.
    pub async fn head_is_right(&self, user: Uuid, workspace: &str, name: &str) -> Result<bool> {
        let head = self.head(user, workspace, name).await?;
        let mut tx = self.begin().await?;
        Ok(state_at(&mut tx, head.commit).await? == head.state)
    }
}

/// Drafts, which only their author sees
impl Store {
    /// A chapter as text, with the user's own drafts in it.
    pub async fn chapter(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: Hash,
        chapter: &str,
    ) -> Result<String> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "").await?;
        let (_, _, state) = with_drafts(&mut tx, access, &branch, from).await?;
        let found = items::find_chapter(&state, chapter);
        let missing = || Error::NotFound(format!("there is no chapter {chapter} on {name}"));
        Ok(items::layout(&state, found.ok_or_else(missing)?.1)?.text)
    }

    /// Gives a chapter a new text, or removes it. `from` is the commit that the
    /// author started from. Returns what the drafts change by now.
    pub async fn edit(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: Hash,
        chapter: &str,
        text: Option<&str>,
    ) -> Result<Vec<Change>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let (committed, _, mut state) = with_drafts(&mut tx, access, &branch, from).await?;
        let edits = items::edit(&state, chapter, text)?;
        save(&mut tx, access, &branch, &committed, &mut state, edits).await?;
        tx.commit().await?;
        Ok(changes(&committed, &state))
    }

    /// Gives one definition, contract or claim a new text, even a new name.
    pub async fn edit_item(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: Hash,
        item: Uuid,
        text: &str,
    ) -> Result<Vec<Change>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let (committed, _, mut state) = with_drafts(&mut tx, access, &branch, from).await?;
        let edits = vec![items::edit_one(&state, item, text)?];
        save(&mut tx, access, &branch, &committed, &mut state, edits).await?;
        tx.commit().await?;
        Ok(changes(&committed, &state))
    }

    /// The newest commit, and the same with the user's own drafts. Refused if
    /// someone else has changed an item since it was drafted.
    pub async fn drafted(&self, user: Uuid, workspace: &str, name: &str) -> Result<(Head, State)> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let state = head_state(&mut tx, branch.id).await?;
        let mut mine = state.clone();
        for draft in drafts(&mut tx, access, &branch).await? {
            if state.get(&draft.item) != draft.base.as_ref() {
                return Err(Error::Moved { now: branch.commit });
            }
            set(&mut mine, draft.item, draft.new);
        }
        Ok((Head { commit: branch.commit, state }, mine))
    }

    /// Who else has drafts of items on this branch, for those who may have some
    /// themselves. It says nothing of what is in them, or of new items.
    pub async fn others(&self, user: Uuid, workspace: &str, name: &str) -> Result<Vec<Notice>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let branch = branch(&mut tx, access, name, "").await?;
        let rows: Vec<(Uuid, String, String, String, String)> = sqlx::query_as(
            "SELECT d.item_id, v.kind, v.body, u.display_name,
                    to_char(d.updated_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI')
             FROM draft d JOIN head h ON h.branch_id = d.branch_id AND h.item_id = d.item_id
             JOIN version v ON v.hash = h.version_hash
             JOIN app_user u ON u.id = d.user_id AND u.active
             JOIN membership m ON m.user_id = u.id AND m.workspace_id = $3
             WHERE d.branch_id = $1 AND d.user_id <> $2
             ORDER BY d.updated_at DESC, u.display_name, d.item_id",
        )
        .bind(branch.id)
        .bind(access.user)
        .bind(access.workspace)
        .fetch_all(&mut *tx)
        .await?;
        let notice = |(item, kind, body, by, at): (_, String, String, _, _)| {
            let body = Body::parse(&kind, &body)?;
            Ok(Notice { item, kind: body.kind(), name: body.name(), by, at })
        };
        rows.into_iter().map(notice).collect()
    }

    pub async fn drafts(&self, user: Uuid, workspace: &str, name: &str) -> Result<Vec<Change>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "").await?;
        let drafts = drafts(&mut tx, access, &branch).await?;
        let changes = drafts.into_iter().map(|d| Change { item: d.item, old: d.base, new: d.new });
        Ok(changes.collect())
    }

    /// Throws away one draft, or all of them on this branch.
    pub async fn discard(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        item: Option<Uuid>,
    ) -> Result<u64> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let branch = branch(&mut tx, access, name, "").await?;
        let count = discard(&mut tx, access, &branch, item).await?;
        tx.commit().await?;
        Ok(count)
    }

    /// Bases the drafts on the newest commit. Where someone else has changed the
    /// same item, `choices` says whether the draft (`Ours`) or the commit
    /// (`Theirs`) counts. Without a choice nothing is written. `from` is the
    /// commit that the drafts started from, for callers that know it: each draft
    /// remembers what it changed, so the rest counts as it is now.
    pub async fn update(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: Option<Hash>,
        choices: &Choices,
    ) -> Result<Hash> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let head = head_state(&mut tx, branch.id).await?;
        let (committed, drafted) = match from {
            Some(from) => {
                let (committed, _, drafted) = with_drafts(&mut tx, access, &branch, from).await?;
                (committed, drafted)
            }
            None => {
                let (mut committed, mut drafted) = (head.clone(), head.clone());
                for draft in drafts(&mut tx, access, &branch).await? {
                    set(&mut committed, draft.item, draft.base);
                    set(&mut drafted, draft.item, draft.new);
                }
                (committed, drafted)
            }
        };
        let merged = merge::merge(&[committed], &drafted, &head, choices);
        let merged = merged.map_err(Error::Conflict)?;
        discard(&mut tx, access, &branch, None).await?;
        for change in changes(&head, &merged) {
            if let Some(version) = &change.new {
                add_item(&mut tx, access, change.item, version).await?;
            }
            sqlx::query(
                "INSERT INTO draft (branch_id, user_id, item_id, base_hash, version_hash)
                 VALUES ($1, $2, $3, $4, $5)",
            )
            .bind(branch.id)
            .bind(access.user)
            .bind(change.item)
            .bind(change.old.map(|v| v.hash))
            .bind(change.new.map(|v| v.hash))
            .execute(&mut *tx)
            .await?;
        }
        tx.commit().await?;
        Ok(branch.commit)
    }
}

/// Moving branches
impl Store {
    pub async fn add_branch(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: &str,
    ) -> Result<Hash> {
        check_name("branch", name)?;
        if unhex(name).is_ok() {
            return invalid("the name of a branch cannot look like a commit");
        }
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let commit = find(&mut tx, access, from).await?;
        let state = state_at(&mut tx, commit).await?;
        let id: Option<Uuid> = sqlx::query_scalar(
            "INSERT INTO branch (workspace_id, name, commit_id) VALUES ($1, $2, $3)
             ON CONFLICT DO NOTHING RETURNING id",
        )
        .bind(access.workspace)
        .bind(name)
        .bind(commit)
        .fetch_optional(&mut *tx)
        .await?;
        let Some(id) = id else { return invalid(format!("there is a branch {name} already")) };
        write_head(&mut tx, id, &changes(&State::new(), &state)).await?;
        tx.commit().await?;
        Ok(commit)
    }

    /// Commits the user's drafts, and the revisions of the code they are about
    /// where `code` names new ones. If the branch has moved since `from`,
    /// nothing is written.
    pub async fn commit(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: Hash,
        message: &str,
        code: &Code,
    ) -> Result<Hash> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        // Whoever comes second waits here, and then sees the new commit.
        let branch = branch(&mut tx, access, name, "FOR UPDATE").await?;
        if branch.commit != from {
            return Err(Error::Moved { now: branch.commit });
        }
        let old = head_state(&mut tx, branch.id).await?;
        let mut new = old.clone();
        for draft in drafts(&mut tx, access, &branch).await? {
            if old.get(&draft.item) != draft.base.as_ref() {
                return Err(Error::Moved { now: branch.commit });
            }
            match draft.new {
                Some(version) => new.insert(draft.item, version),
                None => new.remove(&draft.item),
            };
        }
        let before = snapshot_of(&mut tx, from).await?;
        let snapshot = snapshot(&mut tx, access, before, code).await?;
        if new == old && snapshot == before {
            return invalid("there is nothing to commit");
        }
        let commit = write(&mut tx, access, [Some(from), None], message, snapshot, &old, &new);
        let commit = commit.await?;
        advance(&mut tx, &branch, commit, &changes(&old, &new)).await?;
        discard(&mut tx, access, &branch, None).await?;
        tx.commit().await?;
        Ok(commit)
    }

    /// Merges a branch or commit into a branch. `Ours` is the branch that
    /// receives it.
    #[allow(clippy::too_many_arguments)]
    pub async fn merge(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        from: Hash,
        source: &str,
        message: &str,
        choices: &Choices,
    ) -> Result<Hash> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let branch = branch(&mut tx, access, name, "FOR UPDATE").await?;
        if branch.commit != from {
            return Err(Error::Moved { now: branch.commit });
        }
        let source = find(&mut tx, access, source).await?;
        let plan = Plan::new(&mut tx, from, source).await?;
        let ours = &plan.ours;
        let new =
            merge::merge(&plan.bases, ours, &plan.theirs, choices).map_err(Error::Conflict)?;
        let before = snapshot_of(&mut tx, from).await?;
        let snapshot = snapshot(&mut tx, access, before, &plan.code).await?;
        let parents = [Some(from), Some(source)];
        let commit = write(&mut tx, access, parents, message, snapshot, ours, &new).await?;
        advance(&mut tx, &branch, commit, &changes(ours, &new)).await?;
        tx.commit().await?;
        Ok(commit)
    }

    /// What `merge` would do. Nothing is written.
    pub async fn merge_preview(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        source: &str,
    ) -> Result<Preview> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let source = find(&mut tx, access, source).await?;
        let plan = Plan::new(&mut tx, branch.commit, source).await?;
        let merge = |choices| merge::merge(&plan.bases, &plan.ours, &plan.theirs, choices);
        let (new, conflicts) = match merge(&Choices::new()) {
            Ok(new) => (new, vec![]),
            Err(conflicts) => {
                let ours = conflicts.iter().map(|c| (c.item, Side::Ours)).collect();
                (merge(&ours).map_err(Error::Conflict)?, conflicts)
            }
        };
        let changes = changes(&plan.ours, &new);
        Ok(Preview { commit: branch.commit, changes, conflicts, code: plan.code })
    }
}

/// Everything that a merge looks at.
struct Plan {
    bases: Vec<State>,
    ours: State,
    theirs: State,
    /// The revisions that only the other side has moved to.
    code: Code,
}

impl Plan {
    async fn new(db: &mut Db, from: Hash, source: Hash) -> Result<Plan> {
        let common = merge_bases(db, from, source).await?;
        if common.contains(&source) {
            return invalid("everything there is on this branch already");
        }
        let mut bases = vec![];
        let mut codes = vec![];
        for base in &common {
            bases.push(state_at(db, *base).await?);
            let snapshot = snapshot_of(db, *base).await?;
            codes.push(code_of(db, snapshot).await?);
        }
        // The code has no item to choose a side for. Whoever merges commits the
        // right revision first.
        let our_snapshot = snapshot_of(db, from).await?;
        let our_code = code_of(db, our_snapshot).await?;
        let their_snapshot = snapshot_of(db, source).await?;
        let mut code = Code::new();
        for (repo, theirs) in code_of(db, their_snapshot).await? {
            let ours = our_code.get(&repo);
            if ours == Some(&theirs) || codes.iter().any(|c| c.get(&repo) == Some(&theirs)) {
                continue;
            }
            if ours.is_some() && !codes.iter().any(|c| c.get(&repo) == ours) {
                return invalid(format!(
                    "both branches have moved to other revisions of {repo}; commit the same one \
                     on both first"
                ));
            }
            code.insert(repo, theirs);
        }
        let (ours, theirs) = (state_at(db, from).await?, state_at(db, source).await?);
        Ok(Plan { bases, ours, theirs, code })
    }
}

// Below, all functions work inside the transaction of their caller.

pub(crate) struct Branch {
    pub id: Uuid,
    pub commit: Hash,
}

/// `lock` is `FOR UPDATE` before moving the branch, and `FOR SHARE` to keep
/// others from doing so.
pub(crate) async fn branch(
    db: &mut Db,
    access: Access,
    name: &str,
    lock: &'static str,
) -> Result<Branch> {
    let query = match lock {
        "FOR UPDATE" => {
            "SELECT id, commit_id FROM branch WHERE workspace_id = $1 AND name = $2 FOR UPDATE"
        }
        "FOR SHARE" => {
            "SELECT id, commit_id FROM branch WHERE workspace_id = $1 AND name = $2 FOR SHARE"
        }
        _ => "SELECT id, commit_id FROM branch WHERE workspace_id = $1 AND name = $2",
    };
    let found = sqlx::query_as(query).bind(access.workspace).bind(name).fetch_optional(db).await?;
    let (id, commit) =
        found.ok_or_else(|| Error::NotFound(format!("there is no branch {name:?}")))?;
    Ok(Branch { id, commit })
}

/// A commit by its ID or by the name of a branch.
async fn find(db: &mut Db, access: Access, name: &str) -> Result<Hash> {
    let Ok(id) = unhex(name) else {
        return Ok(branch(db, access, name, "").await?.commit);
    };
    own_commit(db, access, id).await?;
    Ok(id)
}

/// Commits of other workspaces do not exist here.
async fn own_commit(db: &mut Db, access: Access, id: Hash) -> Result<()> {
    let found: Option<i32> =
        sqlx::query_scalar("SELECT 1 FROM spec_commit WHERE id = $1 AND workspace_id = $2")
            .bind(id)
            .bind(access.workspace)
            .fetch_optional(db)
            .await?;
    match found {
        Some(_) => Ok(()),
        None => Err(Error::NotFound(format!("there is no commit {}", hex(&id)))),
    }
}

type Row = (Uuid, Hash, String, String);

fn state(rows: Vec<Row>) -> Result<State> {
    let version = |(id, hash, kind, body): Row| {
        let body = Body::parse(&kind, &body)?;
        Ok((id, Version { hash, body }))
    };
    rows.into_iter().map(version).collect()
}

pub(crate) async fn head_state(db: &mut Db, branch: Uuid) -> Result<State> {
    let rows = sqlx::query_as(
        "SELECT h.item_id, v.hash, v.kind, v.body
         FROM head h JOIN version v ON v.hash = h.version_hash WHERE h.branch_id = $1",
    );
    state(rows.bind(branch).fetch_all(db).await?)
}

/// From the history alone: for each item its newest change.
pub(crate) async fn state_at(db: &mut Db, commit: Hash) -> Result<State> {
    let rows = sqlx::query_as(
        "WITH RECURSIVE line(id, depth) AS (
           SELECT $1::bytea, 0
           UNION ALL
           SELECT c.parent1, depth + 1 FROM line JOIN spec_commit c ON c.id = line.id
           WHERE c.parent1 IS NOT NULL
         ), newest AS (
           SELECT DISTINCT ON (c.item_id) c.item_id, c.version_hash
           FROM line JOIN change c ON c.commit_id = line.id
           ORDER BY c.item_id, line.depth
         )
         SELECT n.item_id, v.hash, v.kind, v.body
         FROM newest n JOIN version v ON v.hash = n.version_hash",
    );
    state(rows.bind(commit).fetch_all(db).await?)
}

pub fn changes(old: &State, new: &State) -> Vec<Change> {
    let ids: std::collections::BTreeSet<&Uuid> = old.keys().chain(new.keys()).collect();
    let all = ids.into_iter().filter(|id| old.get(id) != new.get(id));
    all.map(|id| Change { item: *id, old: old.get(id).cloned(), new: new.get(id).cloned() })
        .collect()
}

struct Draft {
    item: Uuid,
    base: Option<Version>,
    new: Option<Version>,
}

async fn drafts(db: &mut Db, access: Access, branch: &Branch) -> Result<Vec<Draft>> {
    type Side = (Option<Hash>, Option<String>, Option<String>);
    type Row = (
        Uuid,
        Option<Hash>,
        Option<String>,
        Option<String>,
        Option<Hash>,
        Option<String>,
        Option<String>,
    );
    let rows: Vec<Row> = sqlx::query_as(
        "SELECT d.item_id, b.hash, b.kind, b.body, v.hash, v.kind, v.body
         FROM draft d LEFT JOIN version b ON b.hash = d.base_hash
         LEFT JOIN version v ON v.hash = d.version_hash
         WHERE d.branch_id = $1 AND d.user_id = $2 ORDER BY d.item_id",
    )
    .bind(branch.id)
    .bind(access.user)
    .fetch_all(db)
    .await?;
    let version = |side: Side| match side {
        (Some(hash), Some(kind), Some(body)) => {
            Ok(Some(Version { hash, body: Body::parse(&kind, &body)? }))
        }
        _ => Ok::<_, Error>(None),
    };
    let draft = |(item, a, b, c, x, y, z): Row| {
        Ok(Draft { item, base: version((a, b, c))?, new: version((x, y, z))? })
    };
    rows.into_iter().map(draft).collect()
}

/// The state at `from`, the drafts, and the state with the drafts. They have to
/// be based on that commit.
async fn with_drafts(
    db: &mut Db,
    access: Access,
    branch: &Branch,
    from: Hash,
) -> Result<(State, Vec<Draft>, State)> {
    own_commit(db, access, from).await?;
    let committed = match from == branch.commit {
        true => head_state(db, branch.id).await?,
        false => state_at(db, from).await?,
    };
    let drafts = drafts(db, access, branch).await?;
    let mut state = committed.clone();
    for draft in &drafts {
        if committed.get(&draft.item) != draft.base.as_ref() {
            if from == branch.commit {
                return Err(Error::Moved { now: from });
            }
            return invalid(format!("your drafts did not start from the commit {}", hex(&from)));
        }
        match &draft.new {
            Some(version) => state.insert(draft.item, version.clone()),
            None => state.remove(&draft.item),
        };
    }
    Ok((committed, drafts, state))
}

fn set(state: &mut State, item: Uuid, version: Option<Version>) {
    match version {
        Some(version) => state.insert(item, version),
        None => state.remove(&item),
    };
}

/// Writes edits as drafts, and into `state`. One that undoes a change leaves no
/// draft.
async fn save(
    db: &mut Db,
    access: Access,
    branch: &Branch,
    committed: &State,
    state: &mut State,
    edits: Vec<(Uuid, Option<Version>)>,
) -> Result<()> {
    for (item, version) in edits {
        let base = committed.get(&item);
        set(state, item, version.clone());
        if base == version.as_ref() {
            discard(db, access, branch, Some(item)).await?;
            continue;
        }
        if let Some(version) = &version {
            add_item(db, access, item, version).await?;
        }
        sqlx::query(
            "INSERT INTO draft (branch_id, user_id, item_id, base_hash, version_hash)
             VALUES ($1, $2, $3, $4, $5)
             ON CONFLICT (branch_id, user_id, item_id)
             DO UPDATE SET version_hash = $5, updated_at = now()",
        )
        .bind(branch.id)
        .bind(access.user)
        .bind(item)
        .bind(base.map(|v| v.hash))
        .bind(version.map(|v| v.hash))
        .execute(&mut *db)
        .await?;
    }
    Ok(())
}

async fn discard(db: &mut Db, access: Access, branch: &Branch, item: Option<Uuid>) -> Result<u64> {
    let done = sqlx::query(
        "DELETE FROM draft WHERE branch_id = $1 AND user_id = $2
         AND ($3::uuid IS NULL OR item_id = $3)",
    )
    .bind(branch.id)
    .bind(access.user)
    .bind(item)
    .execute(db)
    .await?;
    Ok(done.rows_affected())
}

async fn add_item(db: &mut Db, access: Access, item: Uuid, version: &Version) -> Result<()> {
    sqlx::query(
        "INSERT INTO item (id, workspace_id, kind) VALUES ($1, $2, $3) ON CONFLICT DO NOTHING",
    )
    .bind(item)
    .bind(access.workspace)
    .bind(version.body.kind())
    .execute(&mut *db)
    .await?;
    sqlx::query(
        "INSERT INTO version (hash, kind, body) VALUES ($1, $2, $3) ON CONFLICT DO NOTHING",
    )
    .bind(version.hash)
    .bind(version.body.kind())
    .bind(version.body.json())
    .execute(&mut *db)
    .await?;
    Ok(())
}

/// Adds a commit with everything it needs. No branch moves yet.
async fn write(
    db: &mut Db,
    access: Access,
    parents: [Option<Hash>; 2],
    message: &str,
    snapshot: Hash,
    old: &State,
    new: &State,
) -> Result<Hash> {
    if message.trim().is_empty() {
        return invalid("a commit needs a message");
    }
    items::validate(new)?;
    let formals = items::formals(new)?;
    items::closures(&formals)?;
    let changes = changes(old, new);

    let mut text = String::new();
    for c in &changes {
        let version = c.new.as_ref().map_or("deleted".into(), |v| hex(&v.hash));
        text += &format!("{} {version}\n", c.item);
    }
    let parent = |p: Option<Hash>| p.map_or(vec![], |p| p.to_vec());
    let id = hash_of(&[
        access.workspace.as_bytes(),
        &parent(parents[0]),
        &parent(parents[1]),
        access.user.as_bytes(),
        message.as_bytes(),
        &snapshot,
        text.as_bytes(),
    ]);
    // The same commit can exist if it was made on another branch.
    let added = sqlx::query(
        "INSERT INTO spec_commit (id, workspace_id, parent1, parent2, author_id, message, snapshot_id)
         VALUES ($1, $2, $3, $4, $5, $6, $7) ON CONFLICT DO NOTHING",
    )
    .bind(id)
    .bind(access.workspace)
    .bind(parents[0])
    .bind(parents[1])
    .bind(access.user)
    .bind(message)
    .bind(snapshot)
    .execute(&mut *db)
    .await?;
    for c in &changes {
        if let Some(version) = &c.new {
            add_item(db, access, c.item, version).await?;
        }
        if added.rows_affected() > 0 {
            sqlx::query(
                "INSERT INTO change (commit_id, item_id, version_hash) VALUES ($1, $2, $3)",
            )
            .bind(id)
            .bind(c.item)
            .bind(c.new.as_ref().map(|v| v.hash))
            .execute(&mut *db)
            .await?;
        }
    }
    for (version, item) in direct_dependencies(new, &formals) {
        sqlx::query("INSERT INTO dependency VALUES ($1, $2) ON CONFLICT DO NOTHING")
            .bind(version)
            .bind(item)
            .execute(&mut *db)
            .await?;
    }
    Ok(id)
}

/// The definitions that each formal item names itself, and the contracts that
/// a requirement names.
fn direct_dependencies(state: &State, formals: &[Formal]) -> Vec<(Hash, Uuid)> {
    use stemma_spec::syntax::Item;
    let mut all = vec![];
    for f in formals {
        if let Item::Requirement(r) = &f.item {
            let named = |o: &&Formal| matches!(&o.item, Item::Contract(c) if r.names(&c.function));
            all.extend(formals.iter().filter(named).map(|c| (state[&f.id].hash, c.id)));
        }
        for (name, arguments) in f.item.uses() {
            let defines = |d: &&Formal| match &d.item {
                Item::Define(d) => d.name == name && d.params.len() == arguments,
                _ => false,
            };
            if let Some(d) = formals.iter().find(defines) {
                all.push((state[&f.id].hash, d.id));
            }
        }
    }
    all.sort();
    all.dedup();
    all
}

async fn advance(db: &mut Db, branch: &Branch, commit: Hash, changes: &[Change]) -> Result<()> {
    let moved = sqlx::query("UPDATE branch SET commit_id = $3 WHERE id = $1 AND commit_id = $2")
        .bind(branch.id)
        .bind(branch.commit)
        .bind(commit)
        .execute(&mut *db)
        .await?;
    if moved.rows_affected() != 1 {
        // The row is locked, so this does not happen.
        return Err(Error::Moved { now: branch.commit });
    }
    write_head(db, branch.id, changes).await
}

async fn write_head(db: &mut Db, branch: Uuid, changes: &[Change]) -> Result<()> {
    for c in changes {
        match &c.new {
            Some(version) => {
                sqlx::query(
                    "INSERT INTO head VALUES ($1, $2, $3)
                     ON CONFLICT (branch_id, item_id) DO UPDATE SET version_hash = $3",
                )
                .bind(branch)
                .bind(c.item)
                .bind(version.hash)
                .execute(&mut *db)
                .await?;
            }
            None => {
                sqlx::query("DELETE FROM head WHERE branch_id = $1 AND item_id = $2")
                    .bind(branch)
                    .bind(c.item)
                    .execute(&mut *db)
                    .await?;
            }
        }
    }
    Ok(())
}

async fn snapshot_of(db: &mut Db, commit: Hash) -> Result<Hash> {
    let snapshot = sqlx::query_scalar("SELECT snapshot_id FROM spec_commit WHERE id = $1");
    Ok(snapshot.bind(commit).fetch_one(db).await?)
}

async fn code_of(db: &mut Db, snapshot: Hash) -> Result<Code> {
    let rows: Vec<(String, String)> = sqlx::query_as(
        "SELECT r.name, s.git_sha FROM code_snapshot_repo s JOIN repo r ON r.id = s.repo_id
         WHERE s.snapshot_id = $1",
    )
    .bind(snapshot)
    .fetch_all(db)
    .await?;
    Ok(rows.into_iter().collect())
}

/// The snapshot `before` with some revisions replaced.
async fn snapshot(db: &mut Db, access: Access, before: Hash, code: &Code) -> Result<Hash> {
    if code.is_empty() {
        return Ok(before);
    }
    let mut all = code_of(db, before).await?;
    all.extend(code.clone());
    let mut rows: Vec<(Uuid, String)> = vec![];
    for (repo, revision) in all {
        rows.push((repo_id(db, access, &repo).await?, check_revision(&revision)?));
    }
    write_snapshot(db, access.workspace, rows).await
}

pub(crate) fn check_revision(revision: &str) -> Result<String> {
    let fits = matches!(revision.len(), 40 | 64);
    if !fits || !revision.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return invalid(format!("{revision:?} is not a full git revision"));
    }
    Ok(revision.into())
}

pub(crate) async fn repo_id(db: &mut Db, access: Access, name: &str) -> Result<Uuid> {
    let id = sqlx::query_scalar("SELECT id FROM repo WHERE workspace_id = $1 AND name = $2");
    let id = id.bind(access.workspace).bind(name).fetch_optional(db).await?;
    id.ok_or_else(|| Error::NotFound(format!("there is no repository {name:?}")))
}

async fn write_snapshot(
    db: &mut Db,
    workspace: Uuid,
    mut rows: Vec<(Uuid, String)>,
) -> Result<Hash> {
    rows.sort();
    let text: String = rows.iter().map(|(repo, sha)| format!("{repo} {sha}\n")).collect();
    let id = hash_of(&[workspace.as_bytes(), text.as_bytes()]);
    sqlx::query("INSERT INTO code_snapshot VALUES ($1, $2) ON CONFLICT DO NOTHING")
        .bind(id)
        .bind(workspace)
        .execute(&mut *db)
        .await?;
    for (repo, sha) in rows {
        sqlx::query("INSERT INTO code_snapshot_repo VALUES ($1, $2, $3) ON CONFLICT DO NOTHING")
            .bind(id)
            .bind(repo)
            .bind(sha)
            .execute(&mut *db)
            .await?;
    }
    Ok(id)
}

/// The empty commit that every workspace starts with, and its branch `main`.
pub(crate) async fn first_commit(db: &mut Db, workspace: Uuid, user: Uuid) -> Result<()> {
    let access = Access { user, workspace };
    let snapshot = write_snapshot(db, workspace, vec![]).await?;
    let empty = State::new();
    let message = "Create the workspace";
    let id = write(db, access, [None, None], message, snapshot, &empty, &empty).await?;
    sqlx::query("INSERT INTO branch (workspace_id, name, commit_id) VALUES ($1, 'main', $2)")
        .bind(workspace)
        .bind(id)
        .execute(db)
        .await?;
    Ok(())
}

/// The newest common ancestors: those from which no other one can be reached.
async fn merge_bases(db: &mut Db, a: Hash, b: Hash) -> Result<Vec<Hash>> {
    let (from_a, from_b) = (ancestors(db, a).await?, ancestors(db, b).await?);
    let common: Vec<Hash> = from_a.iter().filter(|c| from_b.contains(*c)).copied().collect();
    let mut older: HashSet<Hash> = HashSet::new();
    for commit in &common {
        if !older.contains(commit) {
            older.extend(ancestors(db, *commit).await?.into_iter().filter(|c| c != commit));
        }
    }
    let mut bases: Vec<Hash> = common.into_iter().filter(|c| !older.contains(c)).collect();
    bases.sort();
    Ok(bases)
}

/// With the commit itself.
async fn ancestors(db: &mut Db, commit: Hash) -> Result<HashSet<Hash>> {
    let all: Vec<Hash> = sqlx::query_scalar(
        "WITH RECURSIVE line(id) AS (
           SELECT $1::bytea
           UNION
           SELECT p.id FROM line JOIN spec_commit c ON c.id = line.id
           CROSS JOIN LATERAL (VALUES (c.parent1), (c.parent2)) p(id) WHERE p.id IS NOT NULL
         )
         SELECT id FROM line",
    )
    .bind(commit)
    .fetch_all(db)
    .await?;
    Ok(all.into_iter().collect())
}

/// The choices for conflicts that a person made: `ours` or `theirs`.
pub fn choice(text: &str) -> Result<Side> {
    match text {
        "ours" => Ok(Side::Ours),
        "theirs" => Ok(Side::Theirs),
        _ => invalid(format!("{text:?} is neither `ours` nor `theirs`")),
    }
}

/// For messages: what is in conflict.
pub fn conflict_name(conflict: &Conflict) -> (&'static str, String) {
    let version = conflict.ours.as_ref().or(conflict.theirs.as_ref()).or(conflict.base.as_ref());
    version.map_or(("item", String::new()), |v| (v.body.kind(), v.body.name()))
}
