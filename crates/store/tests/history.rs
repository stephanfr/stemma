//! Drafts, commits, branches and merges, with several users at once.

mod common;

use common::*;
use sqlx::PgPool;
use stemma_store::history::Code;
use stemma_store::merge::{Choices, Side};
use stemma_store::{Error, MIGRATIONS};

#[sqlx::test(migrator = "MIGRATIONS")]
async fn of_two_commits_at_once_one_succeeds_and_no_edit_is_lost(pool: PgPool) {
    let (store, people) = setup(pool).await;
    write(&store, people.author, "seq", TEXT).await;
    // Many times, since the two have to meet.
    for round in 0..20 {
        let from = head(&store, people.author, "main").await;
        let users = [people.author, people.approver];
        let text = store.chapter(users[0], W, "main", from, "seq").await.unwrap();
        let edits = [
            format!("{text}\nAuthor {round}\n\n```stemma\ndefine author{round} = {round}\n```\n"),
            text.replace(
                "```stemma\ndefine before",
                &format!("Approver {round}\n\n```stemma\ndefine before"),
            ),
        ];
        for (user, edit) in users.iter().zip(&edits) {
            store.edit(*user, W, "main", from, "seq", Some(edit)).await.unwrap();
        }
        let code = Code::new();
        let (a, b) = tokio::join!(
            store.commit(users[0], W, "main", from, "mine", &code),
            store.commit(users[1], W, "main", from, "mine", &code),
        );
        let (winner, loser) = match (&a, &b) {
            (Ok(commit), Err(Error::Moved { now })) if commit == now => (*commit, users[1]),
            (Err(Error::Moved { now }), Ok(commit)) if commit == now => (*commit, users[0]),
            other => panic!("round {round}: {other:?}"),
        };
        assert_eq!(head(&store, loser, "main").await, winner);
        // The other's drafts are still there, and go on top.
        assert!(!store.drafts(loser, W, "main").await.unwrap().is_empty());
        let now = store.update(loser, W, "main", Some(from), &Choices::new()).await.unwrap();
        assert_eq!(now, winner);
        let last = store.commit(loser, W, "main", now, "merged", &code).await.unwrap();
        let text = store.chapter(loser, W, "main", last, "seq").await.unwrap();
        assert!(text.contains(&format!("Author {round}\n")), "{text}");
        assert!(text.contains(&format!("Approver {round}\n")), "{text}");
        assert!(store.head_is_right(loser, W, "main").await.unwrap());
    }
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn the_same_item_needs_a_decision(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let from = write(&store, people.author, "c", "```stemma\ndefine a = 1\n```\n").await;
    let mine = "```stemma\ndefine a = 2\n```\n";
    store.edit(people.author, W, "main", from, "c", Some(mine)).await.unwrap();
    let theirs = write(&store, people.approver, "c", &mine.replace('2', "3")).await;

    let refused = store.update(people.author, W, "main", Some(from), &Choices::new()).await;
    let Err(Error::Conflict(conflicts)) = refused else { panic!("{refused:?}") };
    assert_eq!(conflicts.len(), 1);
    // Nothing was written, so the draft is as it was.
    let text = store.chapter(people.author, W, "main", from, "c").await.unwrap();
    assert_eq!(text, mine);

    let choices = Choices::from([(conflicts[0].item, Side::Ours)]);
    store.update(people.author, W, "main", Some(from), &choices).await.unwrap();
    let text = store.chapter(people.author, W, "main", theirs, "c").await.unwrap();
    assert_eq!(text, mine);
    store.commit(people.author, W, "main", theirs, "mine", &Code::new()).await.unwrap();
    assert!(store.drafts(people.author, W, "main").await.unwrap().is_empty());
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn drafts_are_private_until_committed(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let from = head(&store, people.author, "main").await;
    store.edit(people.author, W, "main", from, "c", Some("secret\n")).await.unwrap();
    for other in [people.viewer, people.approver, people.admin] {
        assert!(store.drafts(other, W, "main").await.unwrap().is_empty());
        let chapter = store.chapter(other, W, "main", from, "c").await;
        assert!(matches!(chapter, Err(Error::NotFound(_))), "{chapter:?}");
        assert!(store.head(other, W, "main").await.unwrap().state.is_empty());
    }
    // Taking an edit back leaves no draft.
    let left = store.edit(people.author, W, "main", from, "c", None).await.unwrap();
    assert!(left.is_empty());
    assert!(store.drafts(people.author, W, "main").await.unwrap().is_empty());
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn branches_merge_item_by_item(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let user = people.author;
    let base = "one\n\n```stemma\ndefine a = 1\ndefine b = 2\n```\n";
    let start = write(&store, user, "c", base).await;
    store.add_branch(user, W, "work", "main").await.unwrap();
    assert!(store.add_branch(user, W, "work", "main").await.is_err());

    write(&store, user, "c", &base.replace("a = 1", "a = 10")).await;
    let edit = base.replace("b = 2", "b = 20");
    store.edit(user, W, "work", start, "c", Some(&edit)).await.unwrap();
    let revision = "0123456789012345678901234567890123456789";
    let code = Code::from([("code".into(), revision.into())]);
    let work = store.commit(user, W, "work", start, "b", &code).await.unwrap();

    let main = head(&store, user, "main").await;
    let changes = store.diff(user, W, "main", "work").await.unwrap();
    assert_eq!(changes.len(), 2);
    let none = Choices::new();
    let merged = store.merge(user, W, "main", main, "work", "merge", &none).await.unwrap();
    let text = store.chapter(user, W, "main", merged, "c").await.unwrap();
    assert_eq!(text, base.replace("a = 1", "a = 10").replace("b = 2", "b = 20"));
    assert!(store.head_is_right(user, W, "main").await.unwrap());
    let log = store.log(user, W, "main").await.unwrap();
    assert_eq!(log[0].parents, [main, work]);
    // The branch had moved to another revision of the code.
    assert_eq!(log[0].code, code);
    assert_eq!(log.len(), 4);

    // Again there is nothing to do, and the other way round nothing conflicts.
    assert!(store.merge(user, W, "main", merged, "work", "merge", &none).await.is_err());
    let back = store.merge(user, W, "work", work, "main", "back", &none).await.unwrap();
    assert!(store.diff(user, W, "main", "work").await.unwrap().is_empty());

    // The same item on both sides.
    let ours = text.replace("a = 10", "a = 11");
    write(&store, user, "c", &ours).await;
    store.edit(user, W, "work", back, "c", Some(&text.replace("a = 10", "a = 12"))).await.unwrap();
    store.commit(user, W, "work", back, "a", &Code::new()).await.unwrap();
    let main = head(&store, user, "main").await;
    let refused = store.merge(user, W, "main", main, "work", "merge", &none).await;
    let Err(Error::Conflict(conflicts)) = refused else { panic!("{refused:?}") };
    assert_eq!(head(&store, user, "main").await, main);
    let choices = Choices::from([(conflicts[0].item, Side::Theirs)]);
    let merged = store.merge(user, W, "main", main, "work", "merge", &choices).await.unwrap();
    let text = store.chapter(user, W, "main", merged, "c").await.unwrap();
    assert!(text.contains("a = 12"));
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn commits_that_make_no_sense_are_refused(pool: PgPool) {
    let (store, people) = setup(pool).await;
    let user = people.author;
    let from = write(&store, user, "one", "```stemma\ndefine a = 1\n```\n").await;
    let none = Code::new();
    let twice = "```stemma\ndefine a = 2\n```\n";
    store.edit(user, W, "main", from, "two", Some(twice)).await.unwrap();
    let refused = store.commit(user, W, "main", from, "x", &none).await.unwrap_err();
    assert!(refused.to_string().contains("already"), "{refused}");
    store.discard(user, W, "main", None).await.unwrap();
    assert!(store.commit(user, W, "main", from, "empty", &none).await.is_err());
    // A text that cannot be read does not even become a draft.
    let broken = store.edit(user, W, "main", from, "one", Some("```stemma\ndefine a =\n```\n"));
    assert!(matches!(broken.await, Err(Error::Invalid(_))));
    for revision in ["main", "0123", "--upload-pack=x", ""] {
        let code = Code::from([("code".into(), revision.into())]);
        assert!(store.commit(user, W, "main", from, "x", &code).await.is_err(), "{revision}");
    }
    assert_eq!(head(&store, user, "main").await, from);
}
