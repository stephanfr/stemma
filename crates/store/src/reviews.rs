//! Requests for review, and what an approval that has lapsed was for.
//!
//! A request holds no approvals. It says which text someone was asked to look
//! at, and whoever approves that text approves it as always.

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};

use sqlx::PgConnection;
use uuid::Uuid;

use crate::history::{branch, head_state, state_at};
use crate::items::{self, Body, Closure, State, Version};
use crate::proofs::authors;
use crate::{Access, Error, Hash, Result, Role, Store, invalid};

/// How many closed requests a list still shows.
const CLOSED: i64 = 20;

/// A formal item in words that people wrote, with the definitions it reaches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wording {
    pub text: String,
    pub definitions: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Given {
    pub name: String,
    pub email: String,
    pub at: String,
    /// The approver also wrote a part of it.
    pub own: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Asked {
    pub item: Uuid,
    pub kind: &'static str,
    pub name: String,
    /// What the request is about.
    pub closure: Hash,
    pub then: Wording,
    /// What is on the branch now, if it is still there.
    pub now: Option<(Hash, Wording)>,
    /// Approvals of what the request is about, and of nothing else.
    pub approvals: Vec<Given>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Review {
    pub id: Uuid,
    /// Name and email address.
    pub by: (String, String),
    pub at: String,
    pub message: String,
    pub commit: Hash,
    /// By whom and when.
    pub closed: Option<(String, String)>,
    pub people: Vec<(String, String)>,
    pub items: Vec<Asked>,
}

/// An approval that no longer counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lapsed {
    pub item: Uuid,
    pub kind: &'static str,
    pub name: String,
    pub by: String,
    pub at: String,
    /// `None` if the approved text was never on this branch.
    pub then: Option<Wording>,
    pub now: Wording,
    /// What an approval of the present text has to name.
    pub closure: Hash,
}

type Db = PgConnection;

impl Store {
    /// Asks people to look at items as they are now. `wanted` is what the
    /// author has seen; if anything in it has changed, nothing is written.
    pub async fn ask(
        &self,
        user: Uuid,
        workspace: &str,
        name: &str,
        message: &str,
        wanted: &[(Uuid, Hash)],
        people: &[String],
    ) -> Result<Uuid> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        if wanted.is_empty() || people.is_empty() {
            return invalid("a request has to name what to look at, and someone to do it");
        }
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let state = head_state(&mut tx, branch.id).await?;
        let closures = items::closures(&items::formals(&state)?)?;
        for (item, seen) in wanted {
            let Some(now) = closures.get(item) else {
                let message = format!("there is no definition or contract {item} on {name}");
                return Err(Error::NotFound(message));
            };
            let body = &state[item].body;
            if matches!(body, Body::Loop(_)) {
                return invalid("what is claimed about a loop is proved and needs no approval");
            }
            if now.hash != *seen {
                return invalid(format!("{} has changed since you looked at it", body.name()));
            }
        }
        let id: Uuid = sqlx::query_scalar(
            "INSERT INTO review (branch_id, commit_id, requested_by, message)
             VALUES ($1, $2, $3, $4) RETURNING id",
        )
        .bind(branch.id)
        .bind(branch.commit)
        .bind(access.user)
        .bind(message.trim())
        .fetch_one(&mut *tx)
        .await?;
        for (item, closure) in wanted {
            sqlx::query("INSERT INTO review_item VALUES ($1, $2, $3) ON CONFLICT DO NOTHING")
                .bind(id)
                .bind(item)
                .bind(closure)
                .execute(&mut *tx)
                .await?;
        }
        for email in people {
            let person = approver(&mut tx, access, email).await?;
            if person == access.user {
                return invalid("you cannot ask yourself for a review");
            }
            sqlx::query("INSERT INTO review_person VALUES ($1, $2) ON CONFLICT DO NOTHING")
                .bind(id)
                .bind(person)
                .execute(&mut *tx)
                .await?;
        }
        tx.commit().await?;
        Ok(id)
    }

    /// Closes a request. For whoever made it, and for admins.
    pub async fn close_review(&self, user: Uuid, workspace: &str, id: Uuid) -> Result<()> {
        let (mut tx, access) = self.enter(user, workspace, Role::Author).await?;
        let found: Option<(Uuid, bool)> = sqlx::query_as(
            "SELECT r.requested_by, m.role = 'admin' FROM review r
             JOIN branch b ON b.id = r.branch_id
             JOIN membership m ON m.workspace_id = b.workspace_id AND m.user_id = $3
             WHERE r.id = $1 AND b.workspace_id = $2 FOR UPDATE OF r",
        )
        .bind(id)
        .bind(access.workspace)
        .bind(access.user)
        .fetch_optional(&mut *tx)
        .await?;
        match found {
            None => return Err(Error::NotFound(format!("there is no request {id}"))),
            Some((by, admin)) if by != access.user && !admin => {
                let message = "only whoever made a request, or an admin, can close it";
                return Err(Error::Forbidden(message.into()));
            }
            Some(_) => {}
        }
        sqlx::query(
            "UPDATE review SET closed_by = $2, closed_at = now()
             WHERE id = $1 AND closed_at IS NULL",
        )
        .bind(id)
        .bind(access.user)
        .execute(&mut *tx)
        .await?;
        Ok(tx.commit().await?)
    }

    /// The open requests, then the last closed ones, each with the newest first.
    pub async fn reviews(&self, user: Uuid, workspace: &str, name: &str) -> Result<Vec<Review>> {
        type Row = (Uuid, Hash, String, String, String, String, Option<String>, Option<String>);
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let rows: Vec<Row> = sqlx::query_as(
            "SELECT * FROM (
               SELECT r.id, r.commit_id, a.display_name, a.email,
                      to_char(r.requested_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI') AS asked,
                      r.message, c.display_name AS closer,
                      to_char(r.closed_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI') AS closed
               FROM review r JOIN app_user a ON a.id = r.requested_by
               LEFT JOIN app_user c ON c.id = r.closed_by
               WHERE r.branch_id = $1
               ORDER BY r.closed_at IS NOT NULL, r.requested_at DESC, r.id
               LIMIT $2 + (SELECT count(*) FROM review WHERE branch_id = $1 AND closed_at IS NULL)
             ) AS shown",
        )
        .bind(branch.id)
        .bind(CLOSED)
        .fetch_all(&mut *tx)
        .await?;
        let now = Known::new(head_state(&mut tx, branch.id).await?)?;
        // Several requests are often about one commit.
        let mut before: HashMap<Hash, (Known, Authors)> = HashMap::new();
        let mut all = vec![];
        for (id, commit, by, email, at, message, closer, closed) in rows {
            if let Entry::Vacant(place) = before.entry(commit) {
                let known = Known::new(state_at(&mut tx, commit).await?)?;
                let wrote = authors(&mut tx, &known.state).await?;
                place.insert((known, wrote));
            }
            let (then, wrote) = &before[&commit];
            let people = sqlx::query_as(
                "SELECT u.display_name, u.email FROM review_person p
                 JOIN app_user u ON u.id = p.user_id WHERE p.review_id = $1 ORDER BY 1, 2",
            );
            let people = people.bind(id).fetch_all(&mut *tx).await?;
            all.push(Review {
                id,
                by: (by, email),
                at,
                message,
                commit,
                closed: closer.zip(closed),
                people,
                items: asked(&mut tx, id, then, wrote, &now).await?,
            });
        }
        Ok(all)
    }

    /// The items whose approval no longer counts, with what was approved last
    /// and what is there now.
    pub async fn lapsed(&self, user: Uuid, workspace: &str, name: &str) -> Result<Vec<Lapsed>> {
        let (mut tx, access) = self.enter(user, workspace, Role::Viewer).await?;
        let branch = branch(&mut tx, access, name, "FOR SHARE").await?;
        let now = Known::new(head_state(&mut tx, branch.id).await?)?;
        let ids: Vec<Uuid> = now.closures.keys().copied().collect();
        let rows: Vec<(Uuid, Hash, String, String)> = sqlx::query_as(
            "SELECT a.item_id, a.closure_hash, u.display_name,
                    to_char(a.approved_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI')
             FROM approval a JOIN app_user u ON u.id = a.approver_id
             WHERE a.item_id = ANY($1) AND a.revoked_at IS NULL
             ORDER BY a.approved_at DESC, u.display_name",
        )
        .bind(&ids)
        .fetch_all(&mut *tx)
        .await?;
        let current: HashSet<Uuid> =
            rows.iter().filter(|r| now.closures[&r.0].hash == r.1).map(|r| r.0).collect();
        let mut newest: BTreeMap<Uuid, (Hash, String, String)> = BTreeMap::new();
        for (item, closure, by, at) in rows {
            if !current.contains(&item) {
                newest.entry(item).or_insert((closure, by, at));
            }
        }
        let wanted = newest.iter().map(|(item, (closure, _, _))| (*item, *closure)).collect();
        let mut then = wordings(&mut tx, branch.commit, &wanted).await?;
        let lapsed = |(item, (_, by, at))| {
            let body = &now.state[&item].body;
            Lapsed {
                item,
                kind: body.kind(),
                name: body.name(),
                by,
                at,
                then: then.remove(&item),
                now: now.wording(item).expect("it has a closure"),
                closure: now.closures[&item].hash,
            }
        };
        Ok(newest.into_iter().map(lapsed).collect())
    }
}

type Authors = HashMap<Uuid, HashSet<Uuid>>;

struct Known {
    state: State,
    closures: HashMap<Uuid, Closure>,
}

impl Known {
    fn new(state: State) -> Result<Known> {
        let closures = items::closures(&items::formals(&state)?)?;
        Ok(Known { state, closures })
    }

    fn wording(&self, item: Uuid) -> Option<Wording> {
        let text = |id: &Uuid| self.state.get(id)?.body.formal().map(String::from);
        let definitions = &self.closures.get(&item)?.definitions;
        Some(Wording {
            text: text(&item)?,
            definitions: definitions.iter().filter_map(text).collect(),
        })
    }
}

async fn asked(
    db: &mut Db,
    review: Uuid,
    then: &Known,
    wrote: &Authors,
    now: &Known,
) -> Result<Vec<Asked>> {
    type Row = (Uuid, Hash, Option<Uuid>, Option<String>, Option<String>, Option<String>);
    let rows: Vec<Row> = sqlx::query_as(
        "SELECT i.item_id, i.closure_hash, u.id, u.display_name, u.email,
                to_char(a.approved_at AT TIME ZONE 'UTC', 'YYYY-MM-DD HH24:MI')
         FROM review_item i
         LEFT JOIN approval a ON a.item_id = i.item_id AND a.closure_hash = i.closure_hash
           AND a.revoked_at IS NULL
         LEFT JOIN app_user u ON u.id = a.approver_id
         WHERE i.review_id = $1 ORDER BY i.item_id, a.approved_at, u.display_name",
    )
    .bind(review)
    .fetch_all(db)
    .await?;
    let mut all: Vec<Asked> = vec![];
    for (item, closure, approver, name, email, at) in rows {
        if all.last().is_none_or(|a| a.item != item) {
            let gone = || Error::Invalid(format!("the text of {item} is gone"));
            let body = &then.state.get(&item).ok_or_else(gone)?.body;
            all.push(Asked {
                item,
                kind: body.kind(),
                name: body.name(),
                closure,
                then: then.wording(item).ok_or_else(gone)?,
                now: now.closures.get(&item).map(|c| c.hash).zip(now.wording(item)),
                approvals: vec![],
            });
        }
        if let (Some(approver), Some(name), Some(email), Some(at)) = (approver, name, email, at) {
            let definitions = then.closures.get(&item).map(|c| &c.definitions);
            let mut parts = std::iter::once(&item).chain(definitions.into_iter().flatten());
            let own = parts.any(|i| wrote.get(i).is_some_and(|a| a.contains(&approver)));
            let last = all.last_mut().expect("one was just added");
            last.approvals.push(Given { name, email, at, own });
        }
    }
    Ok(all)
}

/// A member who may approve.
async fn approver(db: &mut Db, access: Access, email: &str) -> Result<Uuid> {
    let found: Option<(Uuid, String)> = sqlx::query_as(
        "SELECT u.id, m.role FROM app_user u JOIN membership m ON m.user_id = u.id
         WHERE m.workspace_id = $1 AND u.email = $2 AND u.active",
    )
    .bind(access.workspace)
    .bind(email)
    .fetch_optional(db)
    .await?;
    let Some((id, role)) = found else {
        return Err(Error::NotFound(format!("{email} is not a member")));
    };
    if Role::parse(&role)? < Role::Approver {
        return invalid(format!("{email} is {role} and cannot approve"));
    }
    Ok(id)
}

/// Finds the text behind closures by going through the history of a branch.
async fn wordings(
    db: &mut Db,
    commit: Hash,
    wanted: &HashMap<Uuid, Hash>,
) -> Result<HashMap<Uuid, Wording>> {
    type Row = (i32, Uuid, Option<Hash>, Option<String>, Option<String>);
    let mut found = HashMap::new();
    if wanted.is_empty() {
        return Ok(found);
    }
    let rows: Vec<Row> = sqlx::query_as(
        "WITH RECURSIVE line(id, depth) AS (
           SELECT $1::bytea, 0
           UNION ALL
           SELECT c.parent1, depth + 1 FROM line JOIN spec_commit c ON c.id = line.id
           WHERE c.parent1 IS NOT NULL
         )
         SELECT line.depth, c.item_id, v.hash, v.kind, v.body
         FROM line JOIN change c ON c.commit_id = line.id
         LEFT JOIN version v ON v.hash = c.version_hash
         ORDER BY line.depth DESC",
    )
    .bind(commit)
    .fetch_all(db)
    .await?;
    let mut state = State::new();
    for changes in rows.chunk_by(|a, b| a.0 == b.0) {
        for (_, item, hash, kind, body) in changes {
            match (hash, kind, body) {
                (Some(hash), Some(kind), Some(body)) => {
                    let body = Body::parse(kind, body)?;
                    state.insert(*item, Version { hash: *hash, body });
                }
                _ => drop(state.remove(item)),
            }
        }
        // Text that can no longer be read has no closure to compare.
        let Ok(known) = Known::new(state.clone()) else { continue };
        for (item, closure) in wanted {
            if known.closures.get(item).is_some_and(|c| c.hash == *closure)
                && let Some(wording) = known.wording(*item)
            {
                found.insert(*item, wording);
            }
        }
    }
    Ok(found)
}
