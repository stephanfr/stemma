//! `sqlx::test` gives every test its own empty database on the server that
//! DATABASE_URL names. `build.sh` starts a temporary one.

use sqlx::PgPool;
use stemma_store::MIGRATIONS;

const TABLES: &[&str] = &[
    "app_user",
    "approval",
    "branch",
    "change",
    "code_snapshot",
    "code_snapshot_repo",
    "dependency",
    "draft",
    "head",
    "item",
    "membership",
    "package",
    "password",
    "proof",
    "proof_basis",
    "proof_job",
    "proof_subject",
    "repo",
    "review",
    "review_item",
    "review_person",
    "session",
    "source_file",
    "spec_commit",
    "symbol",
    "version",
    "workspace",
];

async fn tables(pool: &PgPool) -> Vec<String> {
    sqlx::query_scalar(
        "SELECT table_name::text FROM information_schema.tables
         WHERE table_schema = 'public' AND table_name NOT LIKE '\\_sqlx%'
         ORDER BY table_name",
    )
    .fetch_all(pool)
    .await
    .unwrap()
}

#[sqlx::test(migrations = false)]
async fn schema_is_created_from_empty(pool: PgPool) {
    assert!(tables(&pool).await.is_empty());
    MIGRATIONS.run(&pool).await.unwrap();
    assert_eq!(tables(&pool).await, TABLES);
    // Running again must change nothing.
    MIGRATIONS.run(&pool).await.unwrap();
    assert_eq!(tables(&pool).await, TABLES);
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn unknown_roles_and_statuses_are_refused(pool: PgPool) {
    let user: uuid::Uuid = sqlx::query_scalar(
        "INSERT INTO app_user (email, display_name) VALUES ('a@example.com', 'A') RETURNING id",
    )
    .fetch_one(&pool)
    .await
    .unwrap();
    let workspace: uuid::Uuid =
        sqlx::query_scalar("INSERT INTO workspace (name) VALUES ('w') RETURNING id")
            .fetch_one(&pool)
            .await
            .unwrap();
    for (role, accepted) in [("owner", false), ("author", true)] {
        let result = sqlx::query("INSERT INTO membership VALUES ($1, $2, $3)")
            .bind(workspace)
            .bind(user)
            .bind(role)
            .execute(&pool)
            .await;
        assert_eq!(result.is_ok(), accepted, "role {role}");
    }
    for (status, accepted) in [("timeout", false), ("unknown", true)] {
        let result = sqlx::query(
            "INSERT INTO proof (query_key, property, status, solver, duration_ms)
             VALUES ('\\x00', 'p', $1, 'z3', 1)",
        )
        .bind(status)
        .execute(&pool)
        .await;
        assert_eq!(result.is_ok(), accepted, "status {status}");
    }
}
