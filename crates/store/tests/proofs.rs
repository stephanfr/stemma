//! Approvals, and the queue that workers take proofs from.

mod common;

use std::collections::BTreeSet;

use common::*;
use serde_json::json;
use sqlx::PgPool;
use stemma_store::items::{closures, formals};
use stemma_store::proofs::{Approvals, Job, Proof, Status, Subject};
use stemma_store::{Error, Hash, MIGRATIONS, Store};
use uuid::Uuid;

async fn approve_all(store: &Store, user: Uuid) {
    let state = store.head(user, W, "main").await.unwrap().state;
    let all = closures(&formals(&state).unwrap()).unwrap();
    let all: Vec<(Uuid, Hash)> = all.into_iter().map(|(item, c)| (item, c.hash)).collect();
    store.approve(user, W, "main", &all).await.unwrap();
}

async fn names(store: &Store, user: Uuid, ids: impl IntoIterator<Item = Uuid>) -> BTreeSet<String> {
    let state = store.head(user, W, "main").await.unwrap().state;
    ids.into_iter().map(|id| state[&id].body.name()).collect()
}

async fn approvals(store: &Store, user: Uuid) -> Approvals {
    store.approvals(user, W, "main").await.unwrap()
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_changed_definition_lapses_exactly_what_depends_on_it(pool: PgPool) {
    let (store, people) = setup(pool).await;
    write(&store, people.author, "seq", TEXT).await;
    let more = "```stemma\ndefine alone = 1\ndefine beside = alone\n```\n";
    write(&store, people.author, "more", more).await;
    approve_all(&store, people.approver).await;
    let all = approvals(&store, people.viewer).await;
    assert_eq!((all.current.len(), all.lapsed.len()), (10, 0));
    assert!(all.current.iter().all(|a| !a.own && a.by == "approver"));

    // `opposite` is used by four of the five contracts, but not by `<`.
    let changed = TEXT.replace("distance(a, b) == 2^31", "distance(b, a) == 2^31");
    write(&store, people.author, "seq", &changed).await;
    let after = approvals(&store, people.viewer).await;
    let lapsed = names(&store, people.viewer, after.lapsed).await;
    let wanted = [
        "opposite",
        "minimaltcpip::operator>",
        "minimaltcpip::operator<=",
        "minimaltcpip::operator>=",
        "minimaltcpip::tcp_receive_buffer::before",
    ];
    assert_eq!(lapsed, wanted.map(String::from).into());
    let current = names(&store, people.viewer, after.current.iter().map(|a| a.item)).await;
    let wanted = ["distance", "before", "minimaltcpip::operator<", "alone", "beside"];
    assert_eq!(current, wanted.map(String::from).into());

    // Changed back, the approvals count again: they are for the content.
    write(&store, people.author, "seq", TEXT).await;
    let again = approvals(&store, people.viewer).await;
    assert_eq!((again.current.len(), again.lapsed.len()), (10, 0));

    // Comments and prose lapse nothing. The prose asks for a second look.
    let reworded = TEXT
        .replace("define before", "# a remark\ndefine before")
        .replace("The class `tcp_sequence` holds", "The class `tcp_sequence` has");
    write(&store, people.author, "seq", &reworded).await;
    let after = approvals(&store, people.viewer).await;
    assert_eq!((after.current.len(), after.lapsed.len()), (10, 0));
    let reworded = names(&store, people.viewer, after.reworded).await;
    // The changed text stands between two blocks.
    let beside = ["before", "opposite", "minimaltcpip::operator<"];
    assert_eq!(reworded, beside.map(String::from).into());
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn approvals_say_who_wrote_what(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let text = "```stemma\ndefine a = 1\n```\n\ntext\n\n```stemma\ndefine b = a\n```\n";
    write(&store, people.author, "c", text).await;
    // The approver writes `a`, on which `b` rests.
    write(&store, people.approver, "c", &text.replace("a = 1", "a = 2")).await;
    approve_all(&store, people.approver).await;
    approve_all(&store, people.admin).await;
    let all = approvals(&store, people.viewer).await.current;
    assert_eq!(all.len(), 4);
    for a in &all {
        assert_eq!(a.own, a.by == "approver", "{a:?}");
    }

    let item = all[0].item;
    assert_eq!(store.withdraw(people.approver, W, item).await.unwrap(), 1);
    let left = approvals(&store, people.viewer).await.current;
    assert_eq!(left.iter().filter(|a| a.item == item).count(), 1);
    // What was seen has to be what is there.
    let old = store.approve(people.approver, W, "main", &[(item, [0; 32])]).await;
    assert!(matches!(old, Err(Error::Invalid(_))));
}

fn job(n: u8) -> Job {
    let subject = Subject {
        repo: "code".into(),
        language: "none".into(),
        symbol: "f".into(),
        instance: "f".into(),
    };
    let request = json!({ "engine": "e1", "n": n });
    Job { key: [n; 32], property: "program".into(), subject, contracts: vec![], request }
}

fn proof(status: Status) -> Proof {
    Proof { status, detail: json!({ "relies_on": [] }), solver: "test".into() }
}

async fn expire(pool: &PgPool) {
    let past = "UPDATE proof_job SET lease_until = now() - interval '1 second'";
    sqlx::query(past).execute(pool).await.unwrap();
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_lost_worker_loses_its_job(pool: PgPool) {
    let (store, people) = setup(pool.clone()).await;
    let (user, one) = (people.author, job(1));
    assert_eq!(store.enqueue(user, W, &[one.clone(), job(2)], false).await.unwrap(), 2);
    assert_eq!(store.enqueue(user, W, std::slice::from_ref(&one), false).await.unwrap(), 0);

    assert!(store.claim("a", "another engine", 60).await.unwrap().is_none());
    let first = store.claim("a", "e1", 60).await.unwrap().unwrap();
    let second = store.claim("b", "e1", 60).await.unwrap().unwrap();
    assert_ne!(first.key, second.key);
    assert!(store.claim("c", "e1", 60).await.unwrap().is_none());

    // `b` keeps its job, and `a` is not heard of again.
    expire(&pool).await;
    assert!(store.renew("b", second.key, 60).await.unwrap());
    let again = store.claim("c", "e1", 60).await.unwrap().unwrap();
    assert_eq!(again.key, first.key);
    // If `a` comes back, its answer does not count.
    assert!(!store.renew("a", first.key, 60).await.unwrap());
    let late = store.finish("a", first.key, &proof(Status::Refuted), 1).await;
    assert!(matches!(late, Err(Error::NotFound(_))));
    store.finish("c", first.key, &proof(Status::Proved), 1).await.unwrap();
    let known = store.proofs(&[first.key]).await.unwrap();
    assert_eq!(known[&first.key].status, Status::Proved);
    // A known answer is not asked for again.
    let jobs = [Job { key: first.key, ..one }];
    assert_eq!(store.enqueue(user, W, &jobs, true).await.unwrap(), 0);
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_job_that_kills_workers_ends_as_unknown(pool: PgPool) {
    let (store, people) = setup(pool.clone()).await;
    let user = people.author;
    store.enqueue(user, W, &[job(1)], false).await.unwrap();
    for n in 0..stemma_store::proofs::ATTEMPTS {
        assert!(store.claim(&format!("w{n}"), "e1", 60).await.unwrap().is_some());
        expire(&pool).await;
    }
    assert!(store.claim("last", "e1", 60).await.unwrap().is_none());
    let known = store.proofs(&[[1; 32]]).await.unwrap();
    assert_eq!(known[&[1; 32]].status, Status::Unknown);

    // It can be tried again on request, and a real answer replaces this one.
    assert_eq!(store.enqueue(user, W, &[job(1)], false).await.unwrap(), 0);
    assert_eq!(store.enqueue(user, W, &[job(1)], true).await.unwrap(), 1);
    let claim = store.claim("w", "e1", 60).await.unwrap().unwrap();
    store.finish("w", claim.key, &proof(Status::Proved), 1).await.unwrap();
    assert_eq!(store.proofs(&[[1; 32]]).await.unwrap()[&[1; 32]].status, Status::Proved);
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn many_workers_share_a_queue(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let jobs: Vec<Job> = (0..40).map(job).collect();
    store.enqueue(people.author, W, &jobs, false).await.unwrap();
    let work = |name: String| {
        let store = store.clone();
        async move {
            let mut done = vec![];
            while let Some(claim) = store.claim(&name, "e1", 60).await.unwrap() {
                store.finish(&name, claim.key, &proof(Status::Proved), 1).await.unwrap();
                done.push(claim.key);
            }
            done
        }
    };
    let workers: Vec<_> = (0..4).map(|n| tokio::spawn(work(format!("w{n}")))).collect();
    let mut all = vec![];
    for worker in workers {
        all.extend(worker.await.unwrap());
    }
    // `claim` skips locked rows, so one may stop early, but nothing is done twice.
    let distinct: BTreeSet<_> = all.iter().collect();
    assert_eq!((all.len(), distinct.len()), (40, 40));
}
