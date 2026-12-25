//! Every write is refused for a role that lacks permission.

mod common;

use std::collections::BTreeMap;
use std::future::Future;

use common::*;
use sqlx::PgPool;
use stemma_store::history::Code;
use stemma_store::items::{closures, formals};
use stemma_store::merge::Choices;
use stemma_store::{Error, MIGRATIONS, Role, Store};

const PACKAGE: &str = include_str!("../../../tests/core/contracts.core");

/// Runs a write as everybody. Those with too low a role are refused before
/// anything else is looked at, so what the others get does not matter.
async fn only_from<T: std::fmt::Debug, F>(
    what: &str,
    people: &People,
    lowest: Role,
    write: impl Fn(uuid::Uuid) -> F,
) where
    F: Future<Output = stemma_store::Result<T>>,
{
    let stranger = write(people.stranger).await;
    assert!(matches!(stranger, Err(Error::NotFound(_))), "{what} by a stranger: {stranger:?}");
    let all = [
        (Role::Viewer, people.viewer),
        (Role::Author, people.author),
        (Role::Approver, people.approver),
        (Role::Admin, people.admin),
    ];
    for (role, user) in all {
        let result = write(user).await;
        let refused = matches!(result, Err(Error::Forbidden(_)));
        assert_eq!(refused, role < lowest, "{what} by {role:?}: {result:?}");
    }
}

async fn counts(pool: &PgPool) -> Vec<i64> {
    let mut all = vec![];
    for query in [
        "SELECT count(*) FROM draft",
        "SELECT count(*) FROM item",
        "SELECT count(*) FROM version",
        "SELECT count(*) FROM spec_commit",
        "SELECT count(*) FROM branch",
        "SELECT count(*) FROM approval",
        "SELECT count(*) FROM package",
        "SELECT count(*) FROM proof_job",
        "SELECT count(*) FROM repo",
        "SELECT count(*) FROM membership",
        "SELECT count(*) FROM review",
        "SELECT count(*) FROM review WHERE closed_at IS NULL",
        "SELECT count(*) FROM source_file",
    ] {
        all.push(sqlx::query_scalar(query).fetch_one(pool).await.unwrap());
    }
    all
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn writes_need_a_role(pool: PgPool) {
    let (store, people) = setup(pool.clone()).await;
    let from = write(&store, people.author, "seq", TEXT).await;
    let state = store.head(people.author, W, "main").await.unwrap().state;
    let formals = formals(&state).unwrap();
    let approvals: Vec<_> =
        closures(&formals).unwrap().into_iter().map(|(item, c)| (item, c.hash)).collect();
    let item = approvals[0].0;
    let (none, code) = (Choices::new(), Code::new());
    let asked = vec!["approver@example.com".to_string()];
    let ask = store.ask(people.author, W, "main", "please", &approvals, &asked);
    let review = ask.await.unwrap();
    let (revision, files) = ("ab".repeat(20), BTreeMap::from([("a.h".into(), "x".into())]));
    let package = package();
    let (store, people) = (&store, &people);
    let (none, code, package, approvals) = (&none, &code, &package, &approvals);
    let (asked, revision, files) = (&asked, &revision, &files);

    // First everything by those who may not, which must leave no trace.
    let before = counts(&pool).await;
    for user in [people.viewer, people.stranger] {
        assert!(store.edit(user, W, "main", from, "x", Some("x\n")).await.is_err());
        assert!(store.discard(user, W, "main", None).await.is_err());
        assert!(store.update(user, W, "main", None, none).await.is_err());
        assert!(store.commit(user, W, "main", from, "m", code).await.is_err());
        assert!(store.add_branch(user, W, "b", "main").await.is_err());
        assert!(store.merge(user, W, "main", from, "main", "m", none).await.is_err());
        assert!(store.add_package(user, W, "code", package).await.is_err());
        assert!(store.approve(user, W, "main", approvals).await.is_err());
        assert!(store.withdraw(user, W, item).await.is_err());
        assert!(store.enqueue(user, W, &[], false).await.is_err());
        assert!(store.edit_item(user, W, "main", from, item, "define x = 1").await.is_err());
        assert!(store.ask(user, W, "main", "m", approvals, asked).await.is_err());
        assert!(store.close_review(user, W, review).await.is_err());
        assert!(store.add_sources(user, W, "code", revision, files).await.is_err());
        // Not a write, but it says who works on what.
        assert!(store.others(user, W, "main").await.is_err());
        assert!(store.add_repo(user, W, "r", "u").await.is_err());
        assert!(store.set_member(user, W, "viewer@example.com", Some(Role::Admin)).await.is_err());
    }
    assert!(store.approve(people.author, W, "main", approvals).await.is_err());
    assert_eq!(counts(&pool).await, before);

    use Role::*;
    let edit = |u| store.edit(u, W, "main", from, "x", Some("x\n"));
    only_from("edit", people, Author, edit).await;
    only_from("discard", people, Author, |u| store.discard(u, W, "main", None)).await;
    only_from("update", people, Author, |u| store.update(u, W, "main", None, none)).await;
    only_from("commit", people, Author, |u| store.commit(u, W, "main", from, "m", code)).await;
    only_from("branch", people, Author, |u| store.add_branch(u, W, "b", "main")).await;
    let merge = |u| store.merge(u, W, "main", from, "main", "m", none);
    only_from("merge", people, Author, merge).await;
    only_from("ingest", people, Author, |u| store.add_package(u, W, "code", package)).await;
    only_from("prove", people, Author, |u| store.enqueue(u, W, &[], false)).await;
    only_from("approve", people, Approver, |u| store.approve(u, W, "main", approvals)).await;
    only_from("withdraw", people, Approver, |u| store.withdraw(u, W, item)).await;
    only_from("add a repository", people, Admin, |u| store.add_repo(u, W, "r", "u")).await;
    let edit_item = |u| store.edit_item(u, W, "main", from, item, "define x = 1");
    only_from("edit one item", people, Author, edit_item).await;
    let ask = |u| store.ask(u, W, "main", "m", approvals, asked);
    only_from("ask for a review", people, Author, ask).await;
    let send = |u| store.add_sources(u, W, "code", revision, files);
    only_from("send source files", people, Author, send).await;
    only_from("see who has drafts", people, Author, |u| store.others(u, W, "main")).await;
    let member = |u| store.set_member(u, W, "stranger@example.com", None);
    only_from("change a member", people, Admin, member).await;
}

fn package() -> Vec<u8> {
    let text = PACKAGE.replace("revision \"\"", &format!("revision \"{}\"", "ab".repeat(20)));
    stemma_core::encode(&stemma_core::read_text(&text).unwrap())
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn accounts_can_be_closed_but_not_the_last_admin(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let token = [7; 32];
    store.open_session(people.author, token, 1).await.unwrap();
    assert_eq!(store.session(token).await.unwrap().unwrap().id, people.author);
    assert!(store.session([8; 32]).await.unwrap().is_none());
    store.set_active("author@example.com", false).await.unwrap();
    assert!(store.session(token).await.unwrap().is_none());
    assert!(store.password("author@example.com").await.unwrap().is_none());
    let read = store.head(people.author, W, "main").await;
    assert!(matches!(read, Err(Error::NotFound(_))));

    store.open_session(people.viewer, token, 0).await.unwrap();
    assert!(store.session(token).await.unwrap().is_none(), "the session has expired");

    let admin = "admin@example.com";
    for role in [None, Some(Role::Viewer)] {
        assert!(store.set_member(people.admin, W, admin, role).await.is_err());
    }
}

/// What one workspace holds does not exist for another.
#[sqlx::test(migrator = "MIGRATIONS")]
async fn workspaces_are_apart(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let commit = write(&store, people.author, "seq", TEXT).await;
    store.add_workspace("other", "stranger@example.com").await.unwrap();
    let store: &Store = &store;
    let stranger = people.stranger;
    let hex = stemma_store::hex(&commit);
    assert!(matches!(store.diff(stranger, "other", "main", &hex).await, Err(Error::NotFound(_))));
    let branch = store.add_branch(stranger, "other", "b", &hex).await;
    assert!(matches!(branch, Err(Error::NotFound(_))));
    let own = store.head(stranger, "other", "main").await.unwrap().commit;
    let merge = store.merge(stranger, "other", "main", own, &hex, "m", &Choices::new()).await;
    assert!(matches!(merge, Err(Error::NotFound(_))));
    let one = std::collections::BTreeSet::from(["a.h".to_string()]);
    let source = store.sources(stranger, "other", "code", &"ab".repeat(20), &one).await;
    assert!(matches!(source, Err(Error::NotFound(_))));
    let preview = store.merge_preview(stranger, "other", "main", &hex).await;
    assert!(matches!(preview, Err(Error::NotFound(_))));
    let state = store.head(people.author, W, "main").await.unwrap().state;
    let closures = closures(&formals(&state).unwrap()).unwrap();
    let (item, closure) = closures.iter().next().unwrap();
    let person = ["approver@example.com".to_string()];
    let wanted = [(*item, closure.hash)];
    let review = store.ask(people.author, W, "main", "m", &wanted, &person).await.unwrap();
    let close = store.close_review(stranger, "other", review).await;
    assert!(matches!(close, Err(Error::NotFound(_))));
    store.approve(people.approver, W, "main", &wanted).await.unwrap();
    let theirs = store.approvals_of(stranger, "other", &state).await.unwrap();
    assert!(theirs.current.is_empty(), "approvals belong to a workspace");
    let chapter = store.chapter(stranger, "other", "main", commit, "seq").await;
    assert!(matches!(chapter, Err(Error::NotFound(_))));
}
