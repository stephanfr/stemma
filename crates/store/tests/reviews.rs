//! Reviews, lapsed approvals, notices of drafts, previews of merges, and source
//! files.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::*;
use sqlx::PgPool;
use stemma_store::history::Code;
use stemma_store::items::{closures, formals};
use stemma_store::merge::{Choices, Side};
use stemma_store::{Error, Hash, MIGRATIONS, Role, Store};
use uuid::Uuid;

const BEFORE: &str = "minimaltcpip::operator<";

/// The item with this name, and its closure.
async fn find(store: &Store, user: Uuid, name: &str) -> (Uuid, Hash) {
    let state = store.head(user, W, "main").await.unwrap().state;
    let formals = formals(&state).unwrap();
    let item = formals.iter().find(|f| f.item.name() == name).unwrap().id;
    (item, closures(&formals).unwrap()[&item].hash)
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_request_shows_who_approved_what(pool: PgPool) {
    let (store, people) = setup(pool).await;
    write(&store, people.author, "seq", TEXT).await;
    let wanted = [find(&store, people.author, BEFORE).await];
    let email = |name: &str| vec![format!("{name}@example.com")];
    let ask = |to: Vec<String>| {
        let store = &store;
        async move { store.ask(people.author, W, "main", " Is it right? ", &wanted, &to).await }
    };
    // Only people who could do it, and only for what is there.
    for wrong in ["viewer", "author", "stranger", "nobody"] {
        assert!(ask(email(wrong)).await.is_err(), "{wrong}");
    }
    assert!(ask(vec![]).await.is_err());
    let old = [(wanted[0].0, [7; 32])];
    let stale = store.ask(people.author, W, "main", "m", &old, &email("approver")).await;
    assert!(stale.unwrap_err().to_string().contains("has changed"));
    let own = store.ask(people.admin, W, "main", "m", &wanted, &email("admin")).await;
    assert!(own.unwrap_err().to_string().contains("yourself"));
    assert!(store.reviews(people.viewer, W, "main").await.unwrap().is_empty());

    let id = ask(email("approver")).await.unwrap();
    let one = store.reviews(people.viewer, W, "main").await.unwrap().remove(0);
    assert_eq!((one.id, one.message.as_str(), one.by.0.as_str()), (id, "Is it right?", "author"));
    assert_eq!(one.people, [("approver".to_string(), "approver@example.com".to_string())]);
    let item = &one.items[0];
    assert_eq!((item.name.as_str(), item.approvals.len()), (BEFORE, 0));
    assert_eq!(item.then.definitions.len(), 1, "`distance`, which it uses");
    assert_eq!(item.now, Some((wanted[0].1, item.then.clone())));

    // A request is no approval, and an approval is not kept twice.
    assert!(store.approvals(people.viewer, W, "main").await.unwrap().current.is_empty());
    store.approve(people.approver, W, "main", &wanted).await.unwrap();
    let one = store.reviews(people.viewer, W, "main").await.unwrap().remove(0);
    let given = &one.items[0].approvals;
    assert_eq!((given.len(), given[0].name.as_str(), given[0].own), (1, "approver", false));
    store.withdraw(people.approver, W, wanted[0].0).await.unwrap();
    let one = store.reviews(people.viewer, W, "main").await.unwrap().remove(0);
    assert!(one.items[0].approvals.is_empty());

    // Another text under the same request: it still shows what was asked.
    store.approve(people.approver, W, "main", &wanted).await.unwrap();
    let text = TEXT.replace("uint32(b - a)", "uint32(b - a + 0)");
    write(&store, people.author, "seq", &text).await;
    let one = store.reviews(people.viewer, W, "main").await.unwrap().remove(0);
    let item = &one.items[0];
    assert_eq!(item.approvals.len(), 1);
    let (now, wording) = item.now.as_ref().unwrap();
    assert_ne!(*now, item.closure);
    assert!(item.then.definitions[0].ends_with("uint32(b - a)"));
    assert!(wording.definitions[0].ends_with("uint32(b - a + 0)"));

    // Closed by whoever asked or by an admin, and by no other.
    let other = store.close_review(people.approver, W, id).await;
    assert!(matches!(other, Err(Error::Forbidden(_))));
    store.close_review(people.author, W, id).await.unwrap();
    store.close_review(people.admin, W, id).await.unwrap();
    let one = store.reviews(people.viewer, W, "main").await.unwrap().remove(0);
    assert_eq!(one.closed.unwrap().0, "author", "the first one counts");
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_lapsed_approval_shows_both_texts(pool: PgPool) {
    let (store, people) = setup(pool).await;
    write(&store, people.author, "seq", TEXT).await;
    let less = find(&store, people.author, BEFORE).await;
    let distance = find(&store, people.author, "distance").await;
    store.approve(people.approver, W, "main", &[less]).await.unwrap();
    assert!(store.lapsed(people.viewer, W, "main").await.unwrap().is_empty());
    // Something in between that has nothing to do with it.
    write(&store, people.author, "other", "Nothing formal.\n").await;
    // The contract stays as it is, but a definition it uses does not.
    let changed = TEXT.replace("uint32(b - a)", "uint32(b - a + 0)");
    write(&store, people.author, "seq", &changed).await;
    let lapsed = store.lapsed(people.viewer, W, "main").await.unwrap();
    assert_eq!(lapsed.len(), 1);
    let (then, now) = (lapsed[0].then.as_ref().unwrap(), &lapsed[0].now);
    assert_eq!((lapsed[0].item, lapsed[0].by.as_str()), (less.0, "approver"));
    assert_eq!(then.text, now.text);
    assert!(then.definitions[0].ends_with("uint32(b - a)"));
    assert!(now.definitions[0].ends_with("uint32(b - a + 0)"));

    // Back again, or approved again: it counts.
    write(&store, people.author, "seq", TEXT).await;
    assert!(store.lapsed(people.viewer, W, "main").await.unwrap().is_empty());

    // Approved on another branch only: there is no old text to show here.
    store.add_branch(people.author, W, "side", "main").await.unwrap();
    let from = head(&store, people.author, "side").await;
    let elsewhere = TEXT.replace("uint32(b - a)", "uint32(b - a - 0)");
    store.edit(people.author, W, "side", from, "seq", Some(&elsewhere)).await.unwrap();
    store.commit(people.author, W, "side", from, "m", &Code::new()).await.unwrap();
    let state = store.head(people.author, W, "side").await.unwrap().state;
    let there = closures(&formals(&state).unwrap()).unwrap()[&distance.0].hash;
    store.approve(people.approver, W, "side", &[(distance.0, there)]).await.unwrap();
    let lapsed = store.lapsed(people.viewer, W, "main").await.unwrap();
    assert_eq!((lapsed.len(), lapsed[0].item, &lapsed[0].then), (1, distance.0, &None));
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn notices_say_who_and_when_but_not_what(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let from = write(&store, people.author, "seq", TEXT).await;
    store.set_member(people.admin, W, "stranger@example.com", Some(Role::Author)).await.unwrap();
    let secret = "define secret(a: uint32) = a";
    let text = TEXT.replace("uint32(b - a)\n```", &format!("uint32(b - a + 0)\n{secret}\n```"));
    store.edit(people.stranger, W, "main", from, "seq", Some(&text)).await.unwrap();
    assert!(store.others(people.stranger, W, "main").await.unwrap().is_empty(), "its own");
    let notices = store.others(people.author, W, "main").await.unwrap();
    let mut names: Vec<_> = notices.iter().map(|n| (n.kind, n.name.as_str())).collect();
    names.sort();
    assert_eq!(names, [("chapter", "seq"), ("definition", "distance")]);
    assert!(notices.iter().all(|n| n.by == "stranger" && !n.at.is_empty()));
    let all = format!("{notices:?}");
    assert!(!all.contains("secret") && !all.contains("+ 0"), "{all}");
    let refused = store.others(people.viewer, W, "main").await;
    assert!(matches!(refused, Err(Error::Forbidden(_))));
    // Whoever is no member any more is not named either.
    store.set_member(people.admin, W, "stranger@example.com", None).await.unwrap();
    assert!(store.others(people.author, W, "main").await.unwrap().is_empty());
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn drafts_can_be_shown_and_brought_up_to_date(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let from = write(&store, people.author, "seq", TEXT).await;
    let (less, _) = find(&store, people.author, BEFORE).await;

    // Another name, and still the same item.
    let text = store.head(people.author, W, "main").await.unwrap().state[&less]
        .body
        .formal()
        .unwrap()
        .replace(BEFORE, "minimaltcpip::is_before");
    store.edit_item(people.author, W, "main", from, less, &text).await.unwrap();
    for wrong in ["define x = 1", "contract", "contract a()\n  returns 1\ndefine x = 1"] {
        let result = store.edit_item(people.author, W, "main", from, less, wrong).await;
        assert!(result.is_err(), "{wrong}");
    }
    let (committed, mine) = store.drafted(people.author, W, "main").await.unwrap();
    assert_eq!(mine[&less].body.name(), "minimaltcpip::is_before");
    assert_eq!(committed.state[&less].body.name(), BEFORE);
    // Nobody else sees any of it.
    let (committed, theirs) = store.drafted(people.approver, W, "main").await.unwrap();
    assert_eq!(committed.state, theirs);

    // Someone else changes the same item.
    let other =
        TEXT.replace("when ahead == 0:         returns false", "when ahead == 0: returns true");
    assert_ne!(other, TEXT);
    let now = write(&store, people.approver, "seq", &other).await;
    let stale = store.drafted(people.author, W, "main").await;
    assert!(matches!(stale, Err(Error::Moved { now: n }) if n == now));
    let conflict = store.update(people.author, W, "main", None, &Choices::new()).await;
    let Err(Error::Conflict(all)) = conflict else { panic!("{conflict:?}") };
    assert_eq!((all.len(), all[0].item), (1, less));
    let names = [&all[0].ours, &all[0].theirs].map(|v| v.as_ref().unwrap().body.name());
    assert_eq!(names, ["minimaltcpip::is_before", BEFORE]);
    let choices = Choices::from([(less, Side::Ours)]);
    store.update(people.author, W, "main", None, &choices).await.unwrap();
    let (_, mine) = store.drafted(people.author, W, "main").await.unwrap();
    assert_eq!(mine[&less].body.name(), "minimaltcpip::is_before");
    store.commit(people.author, W, "main", now, "rename", &Code::new()).await.unwrap();
    assert_eq!(find(&store, people.author, "minimaltcpip::is_before").await.0, less);
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_merge_can_be_seen_before(pool: PgPool) {
    let (store, people) = setup(pool).await;
    write(&store, people.author, "seq", TEXT).await;
    store.add_branch(people.author, W, "side", "main").await.unwrap();
    let from = head(&store, people.author, "side").await;
    let both = TEXT
        .replace("uint32(b - a)", "uint32(b - a + 0)")
        .replace("== 2^31\n```", "== 2^31\ndefine extra = 1\n```");
    store.edit(people.author, W, "side", from, "seq", Some(&both)).await.unwrap();
    store.commit(people.author, W, "side", from, "m", &Code::new()).await.unwrap();

    let preview = store.merge_preview(people.viewer, W, "main", "side").await.unwrap();
    assert!(preview.conflicts.is_empty());
    let kinds: BTreeSet<_> =
        preview.changes.iter().map(|c| c.new.as_ref().unwrap().body.kind()).collect();
    assert_eq!(kinds, BTreeSet::from(["chapter", "definition"]));
    assert_eq!(preview.changes.len(), 3);

    let mine = TEXT.replace("uint32(b - a)", "uint32(b - a - 0)");
    let from = write(&store, people.author, "seq", &mine).await;
    let preview = store.merge_preview(people.viewer, W, "main", "side").await.unwrap();
    assert_eq!((preview.changes.len(), preview.conflicts.len()), (2, 1));
    assert_eq!(head(&store, people.viewer, "main").await, from, "nothing was written");
    // Only the conflict needs a choice, as the preview said.
    let choices = Choices::from([(preview.conflicts[0].item, Side::Theirs)]);
    store.merge(people.author, W, "main", from, "side", "m", &choices).await.unwrap();
    let again = store.merge_preview(people.viewer, W, "main", "side").await;
    assert!(again.unwrap_err().to_string().contains("already"));
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn source_files_are_kept_for_a_revision(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let revision = "ab".repeat(20);
    let files = |all: &[(&str, &str)]| -> BTreeMap<String, String> {
        all.iter().map(|(p, c)| (p.to_string(), c.to_string())).collect()
    };
    let send = |all| {
        let (store, revision) = (&store, &revision);
        async move { store.add_sources(people.author, W, "code", revision, &all).await }
    };
    send(files(&[("a.h", "int a;"), ("@other/b.h", "int b;")])).await.unwrap();
    send(files(&[("a.h", "int c;")])).await.unwrap();
    let wanted: BTreeSet<String> = ["a.h", "@other/b.h", "none"].map(String::from).into();
    let found = store.sources(people.viewer, W, "code", &revision, &wanted).await.unwrap();
    assert_eq!(found, files(&[("a.h", "int c;"), ("@other/b.h", "int b;")]));
    let other = store.sources(people.viewer, W, "code", &"cd".repeat(20), &wanted).await;
    assert!(other.unwrap().is_empty());
    let large = "x".repeat((2 << 20) + 1);
    for bad in [("../a", "x"), ("a", "\0"), ("a", large.as_str())] {
        assert!(send(files(&[bad])).await.is_err());
    }
    let wrong = store.add_sources(people.author, W, "code", "main", &files(&[])).await;
    assert!(wrong.is_err(), "a revision is a full hash");
}
