// Each test uses only a part of this.
#![allow(dead_code)]

use sqlx::PgPool;
use stemma_store::history::Code;
use stemma_store::{Hash, Role, Store};
use uuid::Uuid;

pub const W: &str = "tcp";
pub const TEXT: &str = include_str!("../../../../docs/chapters/sequence-numbers.md");

/// One user for each role, and one who is no member.
pub struct People {
    pub viewer: Uuid,
    pub author: Uuid,
    pub approver: Uuid,
    pub admin: Uuid,
    pub stranger: Uuid,
}

pub async fn setup(pool: PgPool) -> (Store, People) {
    let store = Store::new(pool);
    let mut ids = vec![];
    for name in ["admin", "viewer", "author", "approver", "stranger"] {
        let email = format!("{name}@example.com");
        ids.push(store.add_user(&email, name, "not a real hash").await.unwrap());
    }
    store.add_workspace(W, "admin@example.com").await.unwrap();
    for role in [Role::Viewer, Role::Author, Role::Approver] {
        let email = format!("{}@example.com", role.name());
        store.set_member(ids[0], W, &email, Some(role)).await.unwrap();
    }
    store.add_repo(ids[0], W, "code", "https://example.com/code").await.unwrap();
    let people = People {
        admin: ids[0],
        viewer: ids[1],
        author: ids[2],
        approver: ids[3],
        stranger: ids[4],
    };
    (store, people)
}

pub async fn head(store: &Store, user: Uuid, branch: &str) -> Hash {
    store.head(user, W, branch).await.unwrap().commit
}

/// Edits one chapter and commits it.
pub async fn write(store: &Store, user: Uuid, chapter: &str, text: &str) -> Hash {
    let from = head(store, user, "main").await;
    store.edit(user, W, "main", from, chapter, Some(text)).await.unwrap();
    store.commit(user, W, "main", from, "edit", &Code::new()).await.unwrap()
}
