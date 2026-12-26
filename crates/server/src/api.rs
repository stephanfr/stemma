//! The HTTP interface. Bodies are JSON, except for packages.
//!
//! Users sign in for a token that they send with each request. It is never
//! taken from a cookie, so no other web site can act for them.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use axum::Router;
use axum::body::Bytes;
use axum::extract::{DefaultBodyLimit, FromRequestParts, Path, Query, State};
use axum::http::request::Parts;
use axum::http::{StatusCode, header};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use serde_json::{Value as Json, json};
use stemma_engine::key::Index;
use stemma_store::history::{self, Change, Commit};
use stemma_store::items::{self, State as Items, Version};
use stemma_store::merge::Choices;
use stemma_store::people::User;
use stemma_store::proofs::{Approvals, Proof, Status, Stored};
use stemma_store::reviews::{Review, Wording};
use stemma_store::{Error, Hash, Role, Store, hex, unhex};
use tokio::sync::Semaphore;
use uuid::Uuid;

use crate::auth::{new_token, right_password, token_hash};
use crate::look::{self, Files, Look, Sources, View};
use crate::project::{Loaded, Project};
use crate::report::{Answers, Report};
use crate::{app, page};

const SESSION_HOURS: i32 = 12;
const PACKAGE_LIMIT: usize = 128 << 20;
const LIMIT: usize = 4 << 20;

pub struct App {
    store: Store,
    /// Of the secret that the workers know.
    worker_token: Hash,
    /// Ask a second solver about everything.
    cross_check: bool,
    /// A worker that is silent for so long has lost its job, in seconds.
    lease: i32,
    /// Checking a password takes a lot of memory on purpose.
    passwords: Semaphore,
    /// The packages used last, since reading one takes a while.
    packages: Mutex<Vec<(Hash, Arc<Loaded>)>>,
}

impl App {
    pub fn new(store: Store, worker_secret: &str, cross_check: bool, lease: i32) -> App {
        App {
            store,
            worker_token: token_hash(worker_secret),
            cross_check,
            lease,
            passwords: Semaphore::new(2),
            packages: Mutex::new(vec![]),
        }
    }
}

type Shared = State<Arc<App>>;

pub fn router(app: Arc<App>) -> Router {
    let branch = Router::new()
        .route("/log", get(log))
        .route("/chapters", get(chapters))
        .route("/chapters/{chapter}", get(chapter).post(edit))
        .route("/drafts", get(drafts))
        .route("/discard", post(discard))
        .route("/update", post(update))
        .route("/commit", post(commit))
        .route("/merge", post(merge))
        .route("/export", get(export))
        .route("/status", get(status))
        .route("/prove", post(prove))
        .route("/approve", post(approve))
        .route("/look", post(look))
        .route("/items/{item}", post(edit_item))
        .route("/notices", get(notices))
        .route("/incoming", get(incoming))
        .route("/anchors", post(anchors))
        .route("/lapsed", get(lapsed))
        .route("/reviews", get(reviews).post(ask))
        .route("/weave/{chapter}", get(weave));
    let workspace = Router::new()
        .route("/members", get(members).post(set_member))
        .route("/repos", get(repos).post(add_repo))
        .route("/packages/{repo}", post(ingest).layer(DefaultBodyLimit::max(PACKAGE_LIMIT)))
        .route("/sources/{repo}", post(sources).layer(DefaultBodyLimit::max(PACKAGE_LIMIT)))
        .route("/revisions", get(revisions))
        .route("/reviews/{review}/close", post(close_review))
        .route("/branches", get(branches).post(add_branch))
        .route("/diff", get(diff))
        .route("/withdraw", post(withdraw))
        .nest("/branches/{branch}", branch);
    let worker = Router::new()
        .route("/claim", post(claim))
        .route("/renew", post(renew))
        .route("/release", post(release))
        .route("/finish", post(finish).layer(DefaultBodyLimit::max(PACKAGE_LIMIT)))
        .route("/packages/{hash}", get(package));
    Router::new()
        .route("/sign-in", post(sign_in))
        .route("/sign-out", post(sign_out))
        .route("/workspaces", get(workspaces))
        .nest("/workspaces/{workspace}", workspace)
        .nest("/worker", worker)
        .merge(app::router())
        .layer(DefaultBodyLimit::max(LIMIT))
        .with_state(app)
}

/// Why a request was refused.
#[derive(Debug)]
pub enum Refusal {
    Store(Error),
    NotSignedIn,
    /// A fault of ours.
    Failed,
}

impl From<Error> for Refusal {
    fn from(error: Error) -> Self {
        Refusal::Store(error)
    }
}

type Answer<T = Json> = Result<T, Refusal>;

impl IntoResponse for Refusal {
    fn into_response(self) -> Response {
        let (status, body) = match self {
            Refusal::NotSignedIn => (StatusCode::UNAUTHORIZED, json!({ "error": "sign in first" })),
            Refusal::Failed => (
                StatusCode::INTERNAL_SERVER_ERROR,
                json!({ "error": "the server failed at this request" }),
            ),
            Refusal::Store(error) => {
                let status = match &error {
                    Error::NotFound(_) => StatusCode::NOT_FOUND,
                    Error::Forbidden(_) => StatusCode::FORBIDDEN,
                    Error::Invalid(_) => StatusCode::BAD_REQUEST,
                    Error::Moved { .. } | Error::Conflict(_) => StatusCode::CONFLICT,
                    Error::Database(_) => StatusCode::INTERNAL_SERVER_ERROR,
                };
                let mut body = json!({ "error": error.to_string() });
                match error {
                    Error::Database(e) => {
                        // For the log only: it can hold parts of other requests.
                        eprintln!("stemma-server: {e}");
                        body = json!({ "error": "the database failed" });
                    }
                    Error::Moved { now } => body["now"] = hex(&now).into(),
                    Error::Conflict(all) => {
                        body["conflicts"] = all.iter().map(conflict).collect();
                    }
                    _ => {}
                }
                (status, body)
            }
        };
        reply(status, &body)
    }
}

fn reply(status: StatusCode, body: &Json) -> Response {
    (status, [(header::CONTENT_TYPE, "application/json")], body.to_string()).into_response()
}

/// JSON as an answer.
struct Good(Json);

impl IntoResponse for Good {
    fn into_response(self) -> Response {
        reply(StatusCode::OK, &self.0)
    }
}

fn token(parts: &Parts) -> Option<&str> {
    parts.headers.get(header::AUTHORIZATION)?.to_str().ok()?.strip_prefix("Bearer ")
}

/// Whoever sent the request, with a session that has not ended.
struct SignedIn(User);

impl FromRequestParts<Arc<App>> for SignedIn {
    type Rejection = Refusal;

    async fn from_request_parts(parts: &mut Parts, app: &Arc<App>) -> Answer<Self> {
        let token = token(parts).ok_or(Refusal::NotSignedIn)?;
        let user = app.store.session(token_hash(token)).await?;
        user.map(SignedIn).ok_or(Refusal::NotSignedIn)
    }
}

/// One of our workers. No user can pass for one.
struct Worker;

impl FromRequestParts<Arc<App>> for Worker {
    type Rejection = Refusal;

    async fn from_request_parts(parts: &mut Parts, app: &Arc<App>) -> Answer<Self> {
        // Comparing hashes tells nothing about the secret, however long it takes.
        let known = token(parts).is_some_and(|t| token_hash(t) == app.worker_token);
        known.then_some(Worker).ok_or(Refusal::NotSignedIn)
    }
}

// Reading requests

fn bad<T>(message: impl Into<String>) -> Answer<T> {
    Err(Error::Invalid(message.into()).into())
}

fn body(bytes: &Bytes) -> Answer {
    match serde_json::from_slice(bytes) {
        Ok(value @ Json::Object(_)) => Ok(value),
        _ => bad("the request has to be a JSON object"),
    }
}

fn text<'a>(body: &'a Json, key: &str) -> Answer<&'a str> {
    body[key].as_str().map_or_else(|| bad(format!("{key} has to be a text")), Ok)
}

fn commit_id(body: &Json, key: &str) -> Answer<Hash> {
    Ok(unhex(text(body, key)?)?)
}

fn item(text: &str) -> Answer<Uuid> {
    Uuid::parse_str(text).or_else(|_| bad(format!("{text:?} is not the ID of an item")))
}

/// `{"ITEM": "ours"}`
fn choices(body: &Json) -> Answer<Choices> {
    let mut all = Choices::new();
    for (id, side) in body["choices"].as_object().into_iter().flatten() {
        all.insert(item(id)?, history::choice(side.as_str().unwrap_or(""))?);
    }
    Ok(all)
}

/// `{"code": {"REPO": "REVISION"}}`
fn code(body: &Json) -> history::Code {
    let all = body["code"].as_object().into_iter().flatten();
    all.map(|(repo, revision)| (repo.clone(), revision.as_str().unwrap_or("").into())).collect()
}

/// Which state a request is about: `drafts` and `code`.
fn state_wanted(body: &Json) -> Look {
    let drafts = body["drafts"].as_bool().unwrap_or(false);
    Look { drafts, code: code(body), unsaved: None }
}

/// `{"items": {"ITEM": "CLOSURE"}}`: what the user has seen.
fn seen(body: &Json) -> Answer<Vec<(Uuid, Hash)>> {
    let mut all = vec![];
    for (id, closure) in body["items"].as_object().into_iter().flatten() {
        all.push((item(id)?, unhex(closure.as_str().unwrap_or(""))?));
    }
    match all.is_empty() {
        true => bad("the request names no items"),
        false => Ok(all),
    }
}

// Writing answers

fn version(v: &Option<Version>) -> Json {
    match v.as_ref().map(|v| &v.body) {
        None => Json::Null,
        Some(items::Body::Chapter(c)) => {
            json!({ "chapter": c.name, "items": items::members(c).len() })
        }
        Some(
            items::Body::Prose(text)
            | items::Body::Definition(text)
            | items::Body::Contract(text)
            | items::Body::Loop(text)
            | items::Body::Type(text)
            | items::Body::Requirement(text),
        ) => json!({ "text": text }),
    }
}

fn change(c: &Change) -> Json {
    let known = c.new.as_ref().or(c.old.as_ref());
    json!({
        "item": c.item.to_string(),
        "kind": known.map(|v| v.body.kind()),
        "name": known.map(|v| v.body.name()),
        "old": version(&c.old),
        "new": version(&c.new),
    })
}

fn conflict(c: &stemma_store::merge::Conflict) -> Json {
    let (kind, name) = history::conflict_name(c);
    json!({
        "item": c.item.to_string(),
        "kind": kind,
        "name": name,
        "base": version(&c.base),
        "ours": version(&c.ours),
        "theirs": version(&c.theirs),
    })
}

fn commit_json(c: &Commit) -> Json {
    json!({
        "commit": hex(&c.id),
        "parents": c.parents.iter().map(|p| hex(p)).collect::<Vec<_>>(),
        "author": c.author.0,
        "email": c.author.1,
        "created": c.created,
        "message": c.message,
        "code": c.code,
    })
}

// Signing in

async fn sign_in(State(app): Shared, bytes: Bytes) -> Answer<Good> {
    let body = body(&bytes)?;
    let email = text(&body, "email")?;
    let password = text(&body, "password")?.to_string();
    let known = app.store.password(email).await?;
    let hash = known.as_ref().map(|(_, hash)| hash.clone());
    let _turn = app.passwords.acquire().await.expect("never closed");
    let right = blocking(move || right_password(&password, hash.as_deref())).await?;
    let Some((user, _)) = known.filter(|_| right) else {
        return Err(Error::Forbidden("the email address or the password is wrong".into()).into());
    };
    let token = new_token();
    app.store.open_session(user, token_hash(&token), SESSION_HOURS).await?;
    Ok(Good(json!({ "token": token, "hours": SESSION_HOURS })))
}

async fn sign_out(State(app): Shared, _: SignedIn, headers: axum::http::HeaderMap) -> Answer<Good> {
    let token = headers.get(header::AUTHORIZATION).and_then(|h| h.to_str().ok());
    if let Some(token) = token.and_then(|t| t.strip_prefix("Bearer ")) {
        app.store.close_session(token_hash(token)).await?;
    }
    Ok(Good(json!({})))
}

/// Work that keeps a processor busy must not hold up other requests.
async fn blocking<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> Answer<T> {
    let done = tokio::task::spawn_blocking(work).await;
    done.map_err(|_| Refusal::Failed)
}

// Workspaces

async fn workspaces(State(app): Shared, SignedIn(user): SignedIn) -> Answer<Good> {
    let all = app.store.workspaces(user.id).await?;
    let all: Vec<Json> =
        all.iter().map(|(name, role)| json!({ "name": name, "role": role.name() })).collect();
    Ok(Good(json!({ "user": user.display_name, "email": user.email, "workspaces": all })))
}

async fn members(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
) -> Answer<Good> {
    let all = app.store.members(user.id, &w).await?;
    let member = |(u, role): &(User, Role)| json!({ "email": u.email, "name": u.display_name, "role": role.name() });
    Ok(Good(all.iter().map(member).collect()))
}

async fn set_member(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let role = match &body["role"] {
        Json::Null => None,
        role => Some(Role::parse(role.as_str().unwrap_or(""))?),
    };
    app.store.set_member(user.id, &w, text(&body, "email")?, role).await?;
    Ok(Good(json!({})))
}

async fn repos(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
) -> Answer<Good> {
    let all = app.store.repos(user.id, &w).await?;
    Ok(Good(all.iter().map(|(name, url)| json!({ "name": name, "url": url })).collect()))
}

async fn add_repo(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    app.store.add_repo(user.id, &w, text(&body, "name")?, text(&body, "url")?).await?;
    Ok(Good(json!({})))
}

async fn ingest(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, repo)): Path<(String, String)>,
    content: Bytes,
) -> Answer<Good> {
    let stored = app.store.add_package(user.id, &w, &repo, &content).await?;
    Ok(Good(json!({ "package": hex(&stored.hash), "revision": stored.revision })))
}

// History

async fn branches(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
) -> Answer<Good> {
    let all = app.store.branches(user.id, &w).await?;
    Ok(Good(all.iter().map(|(name, c)| json!({ "name": name, "commit": hex(c) })).collect()))
}

async fn add_branch(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let commit =
        app.store.add_branch(user.id, &w, text(&body, "name")?, text(&body, "from")?).await?;
    Ok(Good(json!({ "commit": hex(&commit) })))
}

type Of = Path<(String, String)>;
type Parameters = Query<BTreeMap<String, String>>;

async fn log(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let all = app.store.log(user.id, &w, &b).await?;
    Ok(Good(all.iter().map(commit_json).collect()))
}

async fn diff(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
    Query(query): Parameters,
) -> Answer<Good> {
    let (Some(old), Some(new)) = (query.get("old"), query.get("new")) else {
        return bad("the request has to name `old` and `new`");
    };
    let all = app.store.diff(user.id, &w, old, new).await?;
    Ok(Good(all.iter().map(change).collect()))
}

async fn chapters(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let head = app.store.head(user.id, &w, &b).await?;
    let names: Vec<&String> = items::chapters(&head.state).iter().map(|(_, c)| &c.name).collect();
    Ok(Good(json!({ "commit": hex(&head.commit), "chapters": names })))
}

/// A chapter with the user's drafts in it, as of the commit they start from.
async fn chapter(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b, name)): Path<(String, String, String)>,
    Query(query): Parameters,
) -> Answer<Good> {
    let from = match query.get("from") {
        Some(from) => unhex(from)?,
        None => app.store.head(user.id, &w, &b).await?.commit,
    };
    let text = app.store.chapter(user.id, &w, &b, from, &name).await?;
    Ok(Good(json!({ "commit": hex(&from), "text": text })))
}

async fn edit(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b, name)): Path<(String, String, String)>,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let from = commit_id(&body, "from")?;
    // Removing a chapter has to be said, not left out by mistake.
    let new = match body["remove"].as_bool() {
        Some(true) => None,
        _ => Some(text(&body, "text")?),
    };
    let all = app.store.edit(user.id, &w, &b, from, &name, new).await?;
    Ok(Good(all.iter().map(change).collect()))
}

async fn drafts(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let all = app.store.drafts(user.id, &w, &b).await?;
    Ok(Good(all.iter().map(change).collect()))
}

async fn discard(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let one = match (&body["item"], body["all"].as_bool()) {
        (Json::String(id), _) => Some(item(id)?),
        (_, Some(true)) => None,
        _ => return bad("the request has to name an `item`, or `all`"),
    };
    let count = app.store.discard(user.id, &w, &b, one).await?;
    Ok(Good(json!({ "discarded": count })))
}

async fn update(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    // Whoever does not know where the drafts started can leave it out.
    let from = match &body["from"] {
        Json::Null => None,
        _ => Some(commit_id(&body, "from")?),
    };
    let now = app.store.update(user.id, &w, &b, from, &choices(&body)?).await?;
    Ok(Good(json!({ "commit": hex(&now) })))
}

async fn commit(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let code = code(&body);
    let (from, message) = (commit_id(&body, "from")?, text(&body, "message")?);
    let id = app.store.commit(user.id, &w, &b, from, message, &code).await?;
    Ok(Good(json!({ "commit": hex(&id) })))
}

async fn merge(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let (from, source) = (commit_id(&body, "from")?, text(&body, "source")?);
    let (message, choices) = (text(&body, "message")?, choices(&body)?);
    let id = app.store.merge(user.id, &w, &b, from, source, message, &choices).await?;
    Ok(Good(json!({ "commit": hex(&id) })))
}

async fn export(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let head = app.store.head(user.id, &w, &b).await?;
    let mut all = serde_json::Map::new();
    for (_, chapter) in items::chapters(&head.state) {
        all.insert(chapter.name.clone(), items::layout(&head.state, chapter)?.text.into());
    }
    Ok(Good(json!({ "commit": hex(&head.commit), "chapters": all })))
}

// Proofs and approvals

impl App {
    async fn parsed(&self, hash: Hash) -> Answer<Arc<Loaded>> {
        {
            let mut known = self.packages.lock().expect("no holder panics");
            if let Some(i) = known.iter().position(|(h, _)| *h == hash) {
                let found = known.remove(i);
                known.push(found.clone());
                return Ok(found.1);
            }
        }
        let Some(content) = self.store.package(hash).await? else {
            return Err(Error::NotFound("the package is gone".into()).into());
        };
        let read = blocking(move || {
            let package = stemma_core::read_binary(&content)?;
            Ok::<_, stemma_core::Error>(Loaded { index: Index::new(&package), package })
        });
        let package = Arc::new(read.await?.map_err(|e| Error::Invalid(e.to_string()))?);
        let mut known = self.packages.lock().expect("no holder panics");
        known.push((hash, package.clone()));
        if known.len() > 8 {
            known.remove(0);
        }
        Ok(package)
    }

    /// Everything about one commit, though others may move the branch meanwhile.
    async fn project(&self, user: Uuid, w: &str, b: &str) -> Answer<(Arc<Project>, Approvals)> {
        let (project, approvals, _) = self.look(user, w, b, &Look::default()).await?;
        Ok((project, approvals))
    }

    /// The same for another state, and the items as they are committed.
    async fn look(
        &self,
        user: Uuid,
        w: &str,
        b: &str,
        look: &Look,
    ) -> Answer<(Arc<Project>, Approvals, Items)> {
        loop {
            let (mut head, committed) = match look.drafts || look.unsaved.is_some() {
                true => {
                    let (head, mine) = self.store.drafted(user, w, b).await?;
                    (history::Head { commit: head.commit, state: mine }, head.state)
                }
                false => {
                    let head = self.store.head(user, w, b).await?;
                    let committed = head.state.clone();
                    (head, committed)
                }
            };
            if let Some((chapter, text)) = &look.unsaved {
                for (item, version) in items::edit(&head.state, chapter, Some(text))? {
                    match version {
                        Some(version) => head.state.insert(item, version),
                        None => head.state.remove(&item),
                    };
                }
            }
            if head.state != committed {
                // What a commit would say, before anyone tries.
                items::validate(&head.state)?;
            }
            let commit = head.commit;
            let mut code = self.store.code(user, w, b).await?;
            code.extend(look.code.clone());
            let stored = self.store.packages_of(user, w, &code).await?;
            let approvals = self.store.approvals_of(user, w, &head.state).await?;
            if self.store.head(user, w, b).await?.commit != commit {
                continue;
            }
            let mut packages: Vec<(Stored, Arc<Loaded>)> = vec![];
            for one in stored {
                let package = self.parsed(one.hash).await?;
                packages.push((one, package));
            }
            let cross_check = self.cross_check;
            let project = blocking(move || Project::new(head, code, packages, cross_check));
            return Ok((Arc::new(project.await??), approvals, committed));
        }
    }

    async fn sources(&self, user: Uuid, w: &str, files: Files) -> Answer<Sources> {
        let mut all = Sources::new();
        for ((repo, revision), paths) in files {
            let found = self.store.sources(user, w, &repo, &revision, &paths).await?;
            all.insert((repo, revision), found);
        }
        Ok(all)
    }

    async fn report(&self, project: &Arc<Project>) -> Answer<Report> {
        let keys: Vec<Hash> = project.jobs().iter().map(|j| j.key).collect();
        // The queue first: a job that ends in between is then in one of them.
        let queued = self.store.queued(&keys).await?;
        let answers = Answers { proofs: self.store.proofs(&keys).await?, queued };
        let project = project.clone();
        blocking(move || Report::new(&project, &answers)).await
    }
}

async fn status(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let (project, approvals) = app.project(user.id, &w, &b).await?;
    let report = app.report(&project).await?;
    Ok(Good(report.json(&project, &approvals)))
}

/// Queues every proof that is missing. With `again`, also those that ended
/// without an answer. With `drafts`, for the user's own drafts,
/// and with `chapter`, only what one chapter rests on.
async fn prove(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let again = body["again"].as_bool().unwrap_or(false);
    let (project, _, _) = app.look(user.id, &w, &b, &state_wanted(&body)).await?;
    let jobs = match body["chapter"].as_str() {
        Some(chapter) => project.jobs_for(chapter),
        None => project.jobs(),
    };
    let jobs: Vec<_> = jobs.into_iter().cloned().collect();
    let queued = app.store.enqueue(user.id, &w, &jobs, again).await?;
    Ok(Good(json!({ "questions": jobs.len(), "queued": queued })))
}

async fn weave(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b, chapter)): Path<(String, String, String)>,
) -> Answer<Response> {
    let (project, approvals) = app.project(user.id, &w, &b).await?;
    let report = app.report(&project).await?;
    let html = page::page(&w, &b, &chapter, &project, &report, &approvals)?;
    // The page needs no script and nothing from elsewhere.
    let policy = "default-src 'none'; style-src 'unsafe-inline'";
    let headers = [
        (header::CONTENT_TYPE, "text/html; charset=utf-8"),
        (header::CONTENT_SECURITY_POLICY, policy),
        (header::X_CONTENT_TYPE_OPTIONS, "nosniff"),
    ];
    Ok((headers, html).into_response())
}

/// `{"items": {"ITEM": "CLOSURE"}}`: what the user has seen and approves.
async fn approve(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let wanted = seen(&body)?;
    app.store.approve(user.id, &w, &b, &wanted).await?;
    Ok(Good(json!({ "approved": wanted.len() })))
}

async fn withdraw(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let count = app.store.withdraw(user.id, &w, item(text(&body, "item")?)?).await?;
    Ok(Good(json!({ "withdrawn": count })))
}

// For the browser

/// A `chapter`, or `items`, with everything known about them. With `text`, the
/// chapter as it would be with this text, of which nothing is kept.
async fn look(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let mut wanted = state_wanted(&body);
    let chapter = body["chapter"].as_str().map(String::from);
    if let (Some(chapter), Some(text)) = (&chapter, body["text"].as_str()) {
        wanted.unsaved = Some((chapter.clone(), text.into()));
    }
    let (project, approvals, committed) = app.look(user.id, &w, &b, &wanted).await?;
    let report = app.report(&project).await?;
    let ids: Vec<Uuid> = match &chapter {
        Some(name) => {
            let found = items::find_chapter(&project.head.state, name);
            found.map_or(vec![], |(_, chapter)| items::members(chapter))
        }
        None => {
            let all = body["items"].as_array().into_iter().flatten();
            all.map(|id| item(id.as_str().unwrap_or(""))).collect::<Answer<_>>()?
        }
    };
    let view = View {
        project: &project,
        report: &report,
        approvals: &approvals,
        committed: &committed,
        user: user.id,
    };
    let sources = app.sources(user.id, &w, view.files(&ids)).await?;
    Ok(Good(view.json(chapter.as_deref(), &ids, &sources)?))
}

/// Gives one item a new text as a draft: `{"from": COMMIT, "text": TEXT}`.
async fn edit_item(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b, id)): Path<(String, String, String)>,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let (from, new) = (commit_id(&body, "from")?, text(&body, "text")?);
    let all = app.store.edit_item(user.id, &w, &b, from, item(&id)?, new).await?;
    Ok(Good(all.iter().map(change).collect()))
}

/// Who else has drafts, and never what is in them.
async fn notices(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let all = app.store.others(user.id, &w, &b).await?;
    let notice = |n: &history::Notice| json!({ "item": n.item.to_string(), "kind": n.kind, "name": n.name, "by": n.by, "at": n.at });
    Ok(Good(all.iter().map(notice).collect()))
}

/// What merging `source` into this branch would do.
async fn incoming(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    Query(query): Parameters,
) -> Answer<Good> {
    let Some(source) = query.get("source") else {
        return bad("the request has to name a `source`");
    };
    let preview = app.store.merge_preview(user.id, &w, &b, source).await?;
    Ok(Good(json!({
        "commit": hex(&preview.commit),
        "changes": preview.changes.iter().map(change).collect::<Vec<_>>(),
        "conflicts": preview.conflicts.iter().map(conflict).collect::<Vec<_>>(),
        "code": preview.code,
    })))
}

/// What becomes of the items if the code moves on: `{"repo", "revision"}`.
async fn anchors(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let (repo, revision) = (text(&body, "repo")?.to_string(), text(&body, "revision")?);
    let next = history::Code::from([(repo.clone(), revision.to_string())]);
    if app.store.packages_of(user.id, &w, &next).await?.is_empty() {
        let message = format!("there is no package for {repo} at {revision}");
        return Err(Error::NotFound(message).into());
    }
    let (now, _, _) = app.look(user.id, &w, &b, &Look::default()).await?;
    let wanted = Look { drafts: true, code: next, unsaved: None };
    let (new, _, _) = app.look(user.id, &w, &b, &wanted).await?;
    let found = {
        let new = new.clone();
        blocking(move || look::moving(&now, &new, &repo)).await?
    };
    let sources = app.sources(user.id, &w, look::moving_files(&found)).await?;
    Ok(Good(json!({
        "commit": hex(&new.head.commit),
        "items": look::moving_json(&found, &new, &sources),
    })))
}

fn wording(w: &Wording) -> Json {
    json!({ "text": w.text, "definitions": w.definitions })
}

async fn lapsed(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let all = app.store.lapsed(user.id, &w, &b).await?;
    let one = |l: &stemma_store::reviews::Lapsed| {
        json!({
            "item": l.item.to_string(),
            "kind": l.kind,
            "name": l.name,
            "by": l.by,
            "at": l.at,
            "then": l.then.as_ref().map(wording),
            "now": wording(&l.now),
            "closure": hex(&l.closure),
        })
    };
    Ok(Good(all.iter().map(one).collect()))
}

fn review_json(r: &Review) -> Json {
    let people = r.people.iter().map(|(name, email)| json!({ "name": name, "email": email }));
    let items = r.items.iter().map(|i| {
        let given = i.approvals.iter();
        let given =
            given.map(|a| json!({ "by": a.name, "email": a.email, "at": a.at, "own": a.own }));
        json!({
            "item": i.item.to_string(),
            "kind": i.kind,
            "name": i.name,
            "closure": hex(&i.closure),
            "then": wording(&i.then),
            "now": i.now.as_ref().map(|(_, now)| wording(now)),
            "same": i.now.as_ref().is_some_and(|(now, _)| *now == i.closure),
            "approvals": given.collect::<Vec<_>>(),
        })
    });
    json!({
        "review": r.id.to_string(),
        "by": r.by.0,
        "email": r.by.1,
        "at": r.at,
        "message": r.message,
        "commit": hex(&r.commit),
        "closed": r.closed.as_ref().map(|(by, at)| json!({ "by": by, "at": at })),
        "people": people.collect::<Vec<_>>(),
        "items": items.collect::<Vec<_>>(),
    })
}

async fn reviews(State(app): Shared, SignedIn(user): SignedIn, Path((w, b)): Of) -> Answer<Good> {
    let all = app.store.reviews(user.id, &w, &b).await?;
    Ok(Good(all.iter().map(review_json).collect()))
}

/// `{"message", "items": {"ITEM": "CLOSURE"}, "people": [EMAIL]}`
async fn ask(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, b)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let people = body["people"].as_array().into_iter().flatten();
    let people: Vec<String> = people.filter_map(|p| p.as_str().map(String::from)).collect();
    let (message, wanted) = (text(&body, "message")?, seen(&body)?);
    let id = app.store.ask(user.id, &w, &b, message, &wanted, &people).await?;
    Ok(Good(json!({ "review": id.to_string() })))
}

async fn close_review(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, id)): Path<(String, String)>,
) -> Answer<Good> {
    app.store.close_review(user.id, &w, item(&id)?).await?;
    Ok(Good(json!({})))
}

/// `{"revision": REVISION, "files": {PATH: TEXT}}`
async fn sources(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path((w, repo)): Of,
    bytes: Bytes,
) -> Answer<Good> {
    let body = body(&bytes)?;
    let mut files = BTreeMap::new();
    for (path, content) in body["files"].as_object().into_iter().flatten() {
        let Some(content) = content.as_str() else { return bad(format!("{path} is not a text")) };
        files.insert(path.clone(), content.to_string());
    }
    app.store.add_sources(user.id, &w, &repo, text(&body, "revision")?, &files).await?;
    Ok(Good(json!({ "files": files.len() })))
}

async fn revisions(
    State(app): Shared,
    SignedIn(user): SignedIn,
    Path(w): Path<String>,
) -> Answer<Good> {
    let all = app.store.revisions(user.id, &w).await?;
    let one = |r: &stemma_store::sources::Revision| json!({ "repo": r.repo, "revision": r.revision, "at": r.at });
    Ok(Good(all.iter().map(one).collect()))
}

// Workers

async fn claim(State(app): Shared, _: Worker, bytes: Bytes) -> Answer<Good> {
    let body = body(&bytes)?;
    let (worker, engine) = (text(&body, "worker")?, text(&body, "engine")?);
    let claim = app.store.claim(worker, engine, app.lease).await?;
    Ok(Good(claim.map_or(
        Json::Null,
        |c| json!({ "key": hex(&c.key), "request": c.request, "seconds": app.lease }),
    )))
}

async fn renew(State(app): Shared, _: Worker, bytes: Bytes) -> Answer<Good> {
    let body = body(&bytes)?;
    let key = commit_id(&body, "key")?;
    Ok(Good(app.store.renew(text(&body, "worker")?, key, app.lease).await?.into()))
}

async fn release(State(app): Shared, _: Worker, bytes: Bytes) -> Answer<Good> {
    let body = body(&bytes)?;
    app.store.release(text(&body, "worker")?, commit_id(&body, "key")?).await?;
    Ok(Good(json!({})))
}

async fn finish(State(app): Shared, _: Worker, bytes: Bytes) -> Answer<Good> {
    let body = body(&bytes)?;
    let answer = &body["answer"];
    let proof = Proof {
        status: Status::parse(text(answer, "status")?)?,
        detail: answer["detail"].clone(),
        solver: text(answer, "solver")?.into(),
    };
    let millis = body["millis"].as_i64().and_then(|n| i32::try_from(n).ok()).unwrap_or(i32::MAX);
    app.store.finish(text(&body, "worker")?, commit_id(&body, "key")?, &proof, millis).await?;
    Ok(Good(json!({})))
}

async fn package(State(app): Shared, _: Worker, Path(hash): Path<String>) -> Answer<Response> {
    match app.store.package(unhex(&hash)?).await? {
        Some(content) => Ok(content.into_response()),
        None => Err(Error::NotFound("there is no such package".into()).into()),
    }
}
