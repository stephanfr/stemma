//! The real programs together: a server on a port of its own, workers, and the
//! command line of several users.
//!
//! `cargo build --workspace` has to come first, since these tests run programs
//! of other crates.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::time::{Duration, Instant};

use serde_json::{Value as Json, json};
use sqlx::PgPool;
use stemma_store::MIGRATIONS;
use stemma_worker::client::{Client, Error};
use uuid::Uuid;

const PASSWORD: &str = "correct horse battery staple";
const REVISION: &str = "0123456789012345678901234567890123456789";
const CODE: &str = include_str!("../../../tests/core/contracts.core");
const CHAPTER: &str = include_str!("../../../tests/core/contracts.md");

fn program(name: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_BIN_EXE_stemma-server")).with_file_name(name);
    assert!(path.exists(), "run `cargo build --workspace` first: there is no {}", path.display());
    path
}

/// Stopped at the end of the test, however it ends.
struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct Setup {
    pool: PgPool,
    directory: PathBuf,
    url: String,
    _server: Running,
}

impl Drop for Setup {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

fn run(command: &mut Command, input: &str) -> Output {
    let command = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = command.spawn().unwrap();
    // It may end without reading.
    let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
    child.wait_with_output().unwrap()
}

fn text(output: &Output) -> String {
    String::from_utf8_lossy(&[&output.stdout[..], &output.stderr[..]].concat()).into()
}

impl Setup {
    /// A workspace `w` with the repository `code`, and one user for each role.
    async fn new(pool: PgPool, options: &[&str]) -> Setup {
        let directory = std::env::temp_dir().join(format!("stemma-test-{}", Uuid::new_v4()));
        std::fs::create_dir(&directory).unwrap();
        let name: String =
            sqlx::query_scalar("SELECT current_database()::text").fetch_one(&pool).await.unwrap();
        // The same server, but the database of this test.
        let base = std::env::var("DATABASE_URL").unwrap();
        let (front, parameters) = base.split_once('?').unwrap_or((&base, ""));
        let database = format!("{}/{name}?{parameters}", front.rsplit_once('/').unwrap().0);
        let server = || {
            let mut command = Command::new(program("stemma-server"));
            command.env("DATABASE_URL", &database);
            command
        };
        for role in ["admin", "viewer", "author", "approver"] {
            let email = format!("{role}@example.com");
            let done = run(server().args(["add-user", &email, "--name", role]), PASSWORD);
            assert!(done.status.success(), "{}", text(&done));
        }
        let done = run(server().args(["add-workspace", "w", "--admin", "admin@example.com"]), "");
        assert!(done.status.success(), "{}", text(&done));

        let mut child = server()
            .args(["serve", "--listen", "127.0.0.1:0", "--worker-token-file"])
            .arg(directory.join("token"))
            .args(options)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut line = String::new();
        BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
        let url = line.trim().strip_prefix("listening on ").expect("the address").to_string();
        let setup = Setup { pool, directory, url, _server: Running(child) };
        for role in ["admin", "viewer", "author", "approver"] {
            let url = setup.url.clone();
            let email = format!("{role}@example.com");
            let done =
                run(setup.command(role).args(["sign-in", &url, "--email", &email]), PASSWORD);
            assert!(done.status.success(), "{}", text(&done));
        }
        for role in ["viewer", "author", "approver"] {
            let email = format!("{role}@example.com");
            setup.good("admin", &["workspace", "set-member", "w", &email, role]);
        }
        setup.good("admin", &["workspace", "add-repo", "w", "code", "https://example.com/code"]);
        setup
    }

    fn command(&self, user: &str) -> Command {
        let mut command = Command::new(program("stemma"));
        command.env("STEMMA_SESSION", self.directory.join(format!("{user}.json")));
        command.current_dir(&self.directory);
        command
    }

    fn cli(&self, user: &str, args: &[&str]) -> Output {
        run(self.command(user).args(args), "")
    }

    /// The command has to succeed.
    fn good(&self, user: &str, args: &[&str]) -> String {
        let output = self.cli(user, args);
        assert!(output.status.success(), "{args:?} by {user}: {}", text(&output));
        text(&output)
    }

    fn token(&self, user: &str) -> String {
        let session = std::fs::read(self.directory.join(format!("{user}.json"))).unwrap();
        let session: Json = serde_json::from_slice(&session).unwrap();
        session["token"].as_str().unwrap().into()
    }

    fn client(&self, user: &str) -> Client {
        Client::new(&self.url, Some(self.token(user))).unwrap()
    }

    fn file(&self, name: &str, content: &str) {
        std::fs::write(self.directory.join(name), content).unwrap();
    }

    fn worker(&self, options: &[&str]) -> Running {
        let mut command = Command::new(program("stemma-worker"));
        command.args(["--server", &self.url, "--token-file"]).arg(self.directory.join("token"));
        Running(command.args(options).spawn().unwrap())
    }

    /// Sends the code and commits a chapter about it.
    fn start(&self, code: &str, chapter: &str) {
        let revised = code.replace("revision \"\"", &format!("revision \"{REVISION}\""));
        assert_ne!(revised, code, "no empty revision to fill in");
        self.file("code.core", &revised);
        self.file("c.md", chapter);
        self.good("author", &["package", "send", "code.core", "w/code"]);
        self.good("author", &["spec", "put", "c", "c.md", "-w", "w"]);
        let revision = format!("code={REVISION}");
        self.good("author", &["spec", "commit", "-m", "start", "--code", &revision, "-w", "w"]);
    }

    fn status(&self) -> Json {
        self.client("viewer").get_json("/workspaces/w/branches/main/status").unwrap()
    }

    /// Commits another text of the chapter.
    fn change(&self, chapter: &str) {
        self.good("author", &["spec", "get", "c", "--out", "c.md", "-w", "w"]);
        self.file("c.md", chapter);
        self.good("author", &["spec", "put", "c", "c.md", "-w", "w"]);
        self.good("author", &["spec", "commit", "-m", "change", "-w", "w"]);
    }
}

fn verdict<'a>(status: &'a Json, name: &str) -> &'a str {
    let items = status["items"].as_array().unwrap();
    items.iter().find(|i| i["name"] == name).unwrap()["verdict"].as_str().unwrap()
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn from_code_to_a_page(pool: PgPool) {
    let setup = Setup::new(pool, &["--cross-check"]).await;
    // A function with two gaps is still one function.
    let gap = |n| format!("gap {n} other.whole \"Reason {n}\" at \"x\" 1:1-1:2 symbol \"none\"\n");
    let absent =
        "symbol \"none\" function \"none\"\n  signature \"none()\"\n  at \"x\" 1:1-1:2\n  hash \"";
    let absent = format!("{absent}{}\"\n\n", "0".repeat(64));
    let code = CODE.replacen("\nsource 1 ", &format!("\n{absent}source 1 "), 1);
    let at = code.find("\ndeclare ").or(code.find("\nprogram ")).unwrap() + 1;
    let code = format!("{}{}{}\n{}", &code[..at], gap(1), gap(2), &code[at..]);
    setup.start(&code, CHAPTER);
    let status = setup.status();
    let functions = status["functions"].as_array().unwrap().iter();
    let absent: Vec<_> = functions.filter(|f| f["name"] == "none").collect();
    assert_eq!(absent.len(), 1, "{absent:?}");
    assert_eq!(absent[0]["verdict"], "unsupported");
    assert_eq!(absent[0]["lines"].as_array().unwrap().len(), 2);
    assert_eq!(verdict(&setup.status(), "fixed.careful"), "unchecked");
    let queued = setup.good("author", &["prove", "-w", "w"]);
    assert!(!queued.starts_with("0 new"), "{queued}");
    assert_eq!(verdict(&setup.status(), "fixed.careful"), "waiting");

    let done = setup.worker(&["--once"]).0.wait().unwrap();
    assert!(done.success());
    let status = setup.status();
    for item in status["items"].as_array().unwrap() {
        let Some(verdict) = item["verdict"].as_str() else { continue };
        let name = item["name"].as_str().unwrap();
        let wanted = match name {
            // Its own checks are the reason for `broken.digit`, which has no contract.
            name if name.starts_with("broken.") => "refuted",
            "device" => "assumed",
            _ => "proved",
        };
        assert_eq!(verdict, wanted, "{item}");
    }
    let count = "SELECT count(*) FROM proof";
    let before: i64 = sqlx::query_scalar(count).fetch_one(&setup.pool).await.unwrap();

    // No worker runs any more, so an answer can only come from the store.
    let again = setup.good("author", &["prove", "-w", "w"]);
    assert!(again.starts_with("0 new"), "{again}");
    // Nor do comments and layout ask for anything, in the code or the chapter.
    let code = code
        .replace("revision \"\"", &format!("revision \"{}\"", REVISION.replace('0', "f")))
        .replace("\"x\" 1:1-1:2", "\"y\" 7:1-7:2");
    setup.file("code.core", &code);
    setup.good("author", &["package", "send", "code.core", "w/code"]);
    setup.good("author", &["spec", "get", "c", "--out", "c.md", "-w", "w"]);
    setup.file("c.md", &CHAPTER.replace("contract doubled", "# remark\ncontract   doubled"));
    setup.good("author", &["spec", "put", "c", "c.md", "-w", "w"]);
    let revision = format!("code={}", REVISION.replace('0', "f"));
    setup.good("author", &["spec", "commit", "-m", "x", "--code", &revision, "-w", "w"]);
    let again = setup.good("author", &["prove", "-w", "w"]);
    assert!(again.starts_with("0 new"), "{again}");
    let after: i64 = sqlx::query_scalar(count).fetch_one(&setup.pool).await.unwrap();
    assert_eq!(before, after);
    // Old answers point into the new code.
    let status = setup.status();
    let lines = status["functions"].as_array().unwrap();
    let digit = lines.iter().find(|f| f["name"] == "broken.digit").unwrap();
    assert!(digit["lines"][0].as_str().unwrap().starts_with("y:7: false for"), "{digit}");

    // A changed definition asks for the proofs that use it, and for no others.
    setup.change(&CHAPTER.replace("largest = 100", "largest = 101"));
    let status = setup.status();
    assert_eq!(verdict(&status, "fixed.careful"), "unchecked");
    assert_eq!(verdict(&status, "ring.before"), "proved");

    setup.good("viewer", &["weave", "c", "--out", "c.html", "-w", "w"]);
    let page = std::fs::read_to_string(setup.directory.join("c.html")).unwrap();
    for part in ["In other words", "Proved: the code does", "Refuted", "Not approved", "Assumed"] {
        assert!(page.contains(part), "{part}");
    }
    setup.good("viewer", &["spec", "export", "--out", "all", "-w", "w"]);
    let exported = std::fs::read_to_string(setup.directory.join("all/c.md")).unwrap();
    assert_eq!(exported, CHAPTER.replace("largest = 100", "largest = 101"));
}

/// What is claimed about a loop is proved with its function, and is nothing
/// that a person approves.
#[sqlx::test(migrator = "MIGRATIONS")]
async fn loops_are_proved_and_not_approved(pool: PgPool) {
    let setup = Setup::new(pool, &[]).await;
    let chapter = include_str!("../../../tests/core/loops.md");
    setup.start(include_str!("../../../tests/core/loops.core"), chapter);
    setup.good("author", &["prove", "-w", "w"]);
    assert!(setup.worker(&["--once"]).0.wait().unwrap().success());
    let status = setup.status();
    let items = status["items"].as_array().unwrap();
    let claims: Vec<_> =
        items.iter().filter(|i| i["name"].as_str().unwrap().starts_with("loop 1 of ")).collect();
    assert_eq!(claims.len(), 10);
    for item in items.iter().filter(|i| !i["verdict"].is_null()) {
        let name = item["name"].as_str().unwrap();
        let wanted = match name.trim_start_matches("loop 1 of ") {
            name if name.starts_with("broken.") => "refuted",
            // It writes, and its contract does not say so.
            "unsupported.write" => "refuted",
            name if name.starts_with("unsupported.") => "unsupported",
            _ => "proved",
        };
        assert_eq!(item["verdict"], wanted, "{item}");
    }
    let start = items.iter().find(|i| i["name"] == "loop 1 of broken.start").unwrap();
    assert!(
        start.to_string().contains("the claim about the loop holds when the loop begins"),
        "{start}"
    );

    let body = json!({ "items": { claims[0]["item"].as_str().unwrap(): claims[0]["closure"] } });
    let asked = setup.client("approver").post_json("/workspaces/w/branches/main/approve", &body);
    let Err(Error::Refused(_, message)) = asked else { panic!("{asked:?}") };
    assert!(message.to_string().contains("needs no approval"), "{message}");

    setup.good("viewer", &["weave", "c", "--out", "c.html", "-w", "w"]);
    let page = std::fs::read_to_string(setup.directory.join("c.html")).unwrap();
    assert!(page.contains("Each time the loop begins or starts over"));
    setup.good("viewer", &["spec", "export", "--out", "all", "-w", "w"]);
    assert_eq!(std::fs::read_to_string(setup.directory.join("all/c.md")).unwrap(), chapter);

    // Another claim asks for its function again, and for nothing else.
    let at = chapter.find("loop 1 of fixed.total").unwrap();
    let (before, after) = chapter.split_at(at);
    setup.change(&format!("{before}{}", after.replacen("keeps", "keeps 1 == 1\n  keeps", 1)));
    let status = setup.status();
    assert_eq!(verdict(&status, "loop 1 of fixed.total"), "unchecked");
    assert_eq!(verdict(&status, "fixed.total"), "unchecked");
    // It relies on the contract of `fixed.total`, which is open now.
    assert_eq!(verdict(&status, "fixed.passes"), "open");
    assert_eq!(verdict(&status, "loop 1 of fixed.claim"), "proved");
    let queued = setup.good("author", &["prove", "-w", "w"]);
    assert!(queued.starts_with("1 new"), "{queued}");
}

/// What always holds for a type is approved like a contract, and proofs rest
/// on it.
#[sqlx::test(migrator = "MIGRATIONS")]
async fn rules_for_types_are_approved_and_relied_on(pool: PgPool) {
    let setup = Setup::new(pool, &[]).await;
    let chapter = include_str!("../../../tests/core/objects.md");
    setup.start(include_str!("../../../tests/core/objects.core"), chapter);
    setup.good("author", &["prove", "-w", "w"]);
    assert!(setup.worker(&["--once"]).0.wait().unwrap().success());
    let status = setup.status();
    let find = |status: &Json, list: &str, name: &str| {
        let mut items = status[list].as_array().unwrap().iter();
        items.find(|i| i["name"] == name).unwrap_or_else(|| panic!("{name}")).clone()
    };
    for item in status["items"].as_array().unwrap() {
        let name = item["name"].as_str().unwrap();
        match name {
            // Nothing to prove by itself.
            "Range" | "View" => assert!(item["verdict"].is_null(), "{item}"),
            name if name.starts_with("broken.") => assert_eq!(item["verdict"], "refuted", "{item}"),
            _ => assert_eq!(item["verdict"], "proved", "{item}"),
        }
    }
    // No contract, but a rule for what it is given.
    let valid = find(&status, "functions", "fixed.valid");
    assert_eq!(valid["verdict"], "proved");
    assert!(valid.to_string().contains("this is about all valid arguments"), "{valid}");
    assert_eq!(find(&status, "functions", "broken.valid")["verdict"], "refuted");

    let approvals = |name: &str| {
        let item = find(&setup.status(), "items", name);
        (item["approvals"].as_array().unwrap().len(), item["lapsed"] == true)
    };
    let approve = |name: &str| {
        let done = run(setup.command("approver").args(["approve", name, "-w", "w"]), "yes\n");
        assert!(done.status.success(), "{}", text(&done));
    };
    approve("Range");
    approve("fixed.always");
    assert_eq!((approvals("Range"), approvals("fixed.always")), ((1, false), (1, false)));

    setup.good("viewer", &["weave", "c", "--out", "c.html", "-w", "w"]);
    let page = std::fs::read_to_string(setup.directory.join("c.html")).unwrap();
    for part in ["For every", "that a function is given or returns", "what always holds for"] {
        assert!(page.contains(part), "{part}");
    }
    setup.good("viewer", &["spec", "export", "--out", "all", "-w", "w"]);
    assert_eq!(std::fs::read_to_string(setup.directory.join("all/c.md")).unwrap(), chapter);

    // Another rule needs another approval, and other proofs.
    setup.change(&chapter.replace("uint32(low) <= uint32(high)", "uint32(low) < uint32(high)"));
    assert_eq!(approvals("Range"), (0, true));
    let status = setup.status();
    assert_eq!(verdict(&status, "fixed.always"), "unchecked");
    assert_eq!(find(&status, "functions", "fixed.valid")["verdict"], "unchecked");
    assert_eq!(verdict(&status, "fixed.leaves"), "proved");
}

/// A proof that rests on something false is not shown as proved.
#[sqlx::test(migrator = "MIGRATIONS")]
async fn nothing_is_proved_on_sand(pool: PgPool) {
    let setup = Setup::new(pool, &[]).await;
    // `doubled` does not do this, and `fixed.careful` relies on it.
    let wrong = CHAPTER.replace(
        "requires n <= largest\n  returns uint32(2 * n)",
        "requires n <= largest\n  when n == 7:  unspecified\n  otherwise:  returns uint32(2 * n)",
    );
    let wrong =
        wrong.replacen("otherwise:  returns uint32(2 * n)", "otherwise:  returns uint32(3 * n)", 1);
    assert_ne!(wrong, CHAPTER);
    // Two cases at once, which would prove anything.
    let wrong = format!(
        "{wrong}\n```stemma\ndefine spare = 1\n```\n"
    )
    .replace("contract fixed.both(a: uint32, b: uint32)\n  returns false",
        "contract fixed.both(a: uint32, b: uint32)\n  when a == 1:  returns false\n  when b == 1:  returns true\n  when a != 1 and b != 1:  returns false");
    setup.start(CODE, &wrong);
    setup.good("author", &["prove", "-w", "w"]);
    assert!(setup.worker(&["--once"]).0.wait().unwrap().success());
    let status = setup.status();
    assert_eq!(verdict(&status, "doubled"), "refuted");
    assert_eq!(verdict(&status, "fixed.both"), "faulty");
    let functions = status["functions"].as_array().unwrap();
    for f in functions.iter().filter(|f| f["name"] == "fixed.careful") {
        assert_ne!(f["verdict"], "proved", "{f}");
    }
    let shown = setup.cli("viewer", &["status", "-w", "w"]);
    assert_eq!(shown.status.code(), Some(1), "{}", text(&shown));
}

/// The state of a process and the number of its parent, from `/proc/N`.
fn state(process: &Path) -> Option<(String, String)> {
    let stat = std::fs::read_to_string(process.join("stat")).ok()?;
    let mut fields = stat.rsplit_once(") ")?.1.split(' ').map(String::from);
    Some((fields.next()?, fields.next()?))
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn a_killed_worker_is_replaced(pool: PgPool) {
    let setup = Setup::new(pool, &["--lease", "1"]).await;
    let slow = include_str!("../../../tests/core/slow.core");
    setup.start(slow, include_str!("../../../tests/core/slow.md"));
    setup.good("author", &["prove", "-w", "w"]);

    let holder = "SELECT worker FROM proof_job WHERE request->>'kind' = 'program'";
    let mut first = setup.worker(&["--jobs", "1"]);
    let start = Instant::now();
    let lost: String = loop {
        let found: Option<Option<String>> =
            sqlx::query_scalar(holder).fetch_optional(&setup.pool).await.unwrap();
        match found {
            Some(Some(worker)) => break worker,
            Some(None) => assert!(start.elapsed().as_secs() < 60, "no worker took the job"),
            None => panic!("the proof was over before anyone could stop it"),
        }
        tokio::time::sleep(Duration::from_millis(5)).await;
    };
    // The process that does the proof, by the number of its parent.
    let parent = first.0.id().to_string();
    let inner = loop {
        let mut processes = std::fs::read_dir("/proc").unwrap().map(|entry| entry.unwrap().path());
        if let Some(found) = processes.find(|p| state(p).is_some_and(|(_, of)| of == parent)) {
            break found;
        }
        assert!(start.elapsed().as_secs() < 60, "the proof never began");
        tokio::time::sleep(Duration::from_millis(5)).await;
    };
    // SIGKILL, so it cannot say goodbye.
    first.0.kill().unwrap();
    first.0.wait().unwrap();
    let killed = Instant::now();
    while state(&inner).is_some_and(|(state, _)| state != "Z") {
        assert!(killed.elapsed().as_secs() < 2, "a proof goes on for nobody");
        tokio::time::sleep(Duration::from_millis(5)).await;
    }
    assert_eq!(verdict(&setup.status(), "factors"), "waiting");
    let left: Option<String> = sqlx::query_scalar(holder).fetch_one(&setup.pool).await.unwrap();
    assert_eq!(left.as_ref(), Some(&lost), "the job is still in the name of the lost worker");

    let _second = setup.worker(&["--jobs", "1"]);
    let shown = setup.good("author", &["prove", "--wait", "-w", "w"]);
    assert!(shown.starts_with("0 new"), "{shown}");
    assert_eq!(verdict(&setup.status(), "factors"), "proved");
    let jobs: i64 =
        sqlx::query_scalar("SELECT count(*) FROM proof_job").fetch_one(&setup.pool).await.unwrap();
    assert_eq!(jobs, 0);
}

fn refused(result: Result<Json, Error>) -> Option<u16> {
    match result {
        Err(Error::Refused(status, _)) => Some(status),
        Ok(_) => None,
        Err(error) => panic!("{error}"),
    }
}

/// The same over HTTP as in the store: who may write what, and that nobody can
/// do anything without signing in.
#[sqlx::test(migrator = "MIGRATIONS")]
async fn every_request_needs_the_right_role(pool: PgPool) {
    let setup = Setup::new(pool, &[]).await;
    setup.start(CODE, CHAPTER);
    let commit = setup.status()["commit"].clone();
    let branch = |rest: &str| format!("/workspaces/w/branches/main/{rest}");
    let item = setup.status()["items"][0].clone();
    let id = item["item"].as_str().unwrap();
    let writes = [
        ("author", branch("chapters/new"), json!({ "from": commit, "text": "x\n" })),
        ("author", branch("discard"), json!({ "all": true })),
        ("author", branch("update"), json!({ "from": commit })),
        ("author", branch("commit"), json!({ "from": commit, "message": "m" })),
        ("author", branch("merge"), json!({ "from": commit, "source": "main", "message": "m" })),
        ("author", branch("prove"), json!({})),
        ("author", "/workspaces/w/branches".into(), json!({ "name": "b", "from": "main" })),
        ("author", "/workspaces/w/packages/code".into(), json!({})),
        ("approver", branch("approve"), json!({ "items": { id: item["closure"] } })),
        ("approver", "/workspaces/w/withdraw".into(), json!({ "item": id })),
        ("admin", "/workspaces/w/repos".into(), json!({ "name": "r", "url": "u" })),
        (
            "admin",
            "/workspaces/w/members".into(),
            json!({ "email": "viewer@example.com", "role": "viewer" }),
        ),
    ];
    let roles = ["viewer", "author", "approver", "admin"];
    let clients = roles.map(|role| setup.client(role));
    let nobody = Client::new(&setup.url, None).unwrap();
    let forged = Client::new(&setup.url, Some("0".repeat(64))).unwrap();
    let rank = |role: &str| roles.iter().position(|r| *r == role).unwrap();
    for (lowest, path, body) in &writes {
        for client in [&nobody, &forged] {
            assert_eq!(refused(client.post_json(path, body)), Some(401), "{path}");
        }
        for (role, client) in roles.iter().zip(&clients) {
            let status = refused(client.post_json(path, body));
            let forbidden = status == Some(403);
            assert_eq!(forbidden, rank(role) < rank(lowest), "{path} by {role}: {status:?}");
        }
    }
    for path in [&branch("status"), &branch("export"), &branch("log"), &"/workspaces".into()] {
        assert_eq!(refused(nobody.get_json(path)), Some(401), "{path}");
        assert_eq!(refused(clients[0].get_json(path)), None, "{path}");
    }
    // Only workers record proofs, whoever else may do what.
    let secret = std::fs::read_to_string(setup.directory.join("token")).unwrap();
    let worker = Client::new(&setup.url, Some(secret.trim().into())).unwrap();
    for path in ["claim", "renew", "release", "finish"] {
        let body = json!({ "worker": "me", "engine": "e", "key": "0".repeat(64),
                           "answer": { "status": "proved", "solver": "me" } });
        let path = format!("/worker/{path}");
        for client in clients.iter().chain([&nobody, &forged]) {
            assert_eq!(refused(client.post_json(&path, &body)), Some(401), "{path}");
        }
        assert_ne!(refused(worker.post_json(&path, &body)), Some(401), "{path}");
    }
    assert_eq!(refused(worker.get_json("/workspaces")), Some(401));

    let wrong = json!({ "email": "admin@example.com", "password": "correct horse battery" });
    assert_eq!(refused(nobody.post_json("/sign-in", &wrong)), Some(403));
    setup.good("admin", &["sign-out"]);
    assert_eq!(refused(clients[3].get_json("/workspaces")), Some(401));
}

#[sqlx::test(migrator = "MIGRATIONS")]
async fn two_authors_and_an_approver(pool: PgPool) {
    let setup = Setup::new(pool, &[]).await;
    let base = "# Title\n\n```stemma\ndefine a = 1\ndefine b = a\ndefine c = 3\n```\n";
    setup.start(CODE, base);
    // Both start from the same commit.
    let put = |user: &str, text: &str| {
        setup.good(user, &["spec", "get", "c", "--out", "c.md", "-w", "w"]);
        setup.file("c.md", text);
        setup.good(user, &["spec", "put", "c", "c.md", "-w", "w"]);
    };
    let commit = ["spec", "commit", "-m", "m", "-w", "w"];
    put("author", &base.replace("a = 1", "a = 2"));
    put("admin", &base.replace("c = 3", "c = 4"));
    setup.good("author", &commit);
    let late = setup.cli("admin", &commit);
    assert!(!late.status.success());
    assert!(text(&late).contains("stemma spec update"), "{}", text(&late));
    setup.good("admin", &["spec", "update", "-w", "w"]);
    setup.good("admin", &commit);
    let both = base.replace("a = 1", "a = 2").replace("c = 3", "c = 4");
    assert_eq!(setup.good("viewer", &["spec", "get", "c", "-w", "w"]), both);

    // An old copy of the chapter does not undo what came after it.
    setup.file("c.md", &base.replace("b = a", "b = a + 1"));
    setup.good("author", &["spec", "put", "c", "c.md", "-w", "w"]);
    let stale = setup.cli("author", &commit);
    let now = setup.good("viewer", &["spec", "get", "c", "-w", "w"]);
    assert!(!stale.status.success() && now == both, "{}\n{now}", text(&stale));
    setup.good("author", &["spec", "discard", "--all", "-w", "w"]);
    // Nor does someone who has never read it get to replace it.
    let unread = setup.cli("approver", &["spec", "put", "c", "c.md", "-w", "w"]);
    assert!(text(&unread).contains("get it first"), "{}", text(&unread));

    // Approving asks, and takes only a yes.
    let approve =
        |answer: &str| run(setup.command("approver").args(["approve", "b", "-w", "w"]), answer);
    assert!(!approve("").status.success());
    let shown = approve("yes\n");
    assert!(shown.status.success() && text(&shown).contains("define a = 2"), "{}", text(&shown));
    let approvals = |name: &str| {
        let status = setup.status();
        let items = status["items"].as_array().unwrap();
        let item = items.iter().find(|i| i["name"] == name).unwrap();
        (item["approvals"].as_array().unwrap().len(), item["lapsed"] == true)
    };
    assert_eq!((approvals("a"), approvals("b")), ((0, false), (1, false)));
    setup.change(&both.replace("c = 4", "c = 5"));
    assert_eq!(approvals("b"), (1, false));
    setup.change(&both.replace("a = 2", "a = 3"));
    assert_eq!(approvals("b"), (0, true));
}

/// What the browser asks for: one chapter, drafts, previews, and nothing that
/// someone else must not see.
#[sqlx::test(migrator = "MIGRATIONS")]
async fn drafts_are_checked_before_they_are_committed(pool: PgPool) {
    let setup = Setup::new(pool, &[]).await;
    setup.start(CODE, CHAPTER);
    let branch = "/workspaces/w/branches/main";
    let author = setup.client("author");
    let post = |client: &Client, path: &str, body: Json| {
        client.post_json(&format!("{branch}{path}"), &body)
    };
    // A chapter without contracts asks for nothing.
    let all = post(&author, "/look", json!({ "chapter": "c" })).unwrap();
    let from = all["commit"].as_str().unwrap();
    let prose = json!({ "from": from, "text": "Only prose.\n" });
    post(&author, "/chapters/other", prose).unwrap();
    let one = json!({ "chapter": "other", "drafts": true });
    assert_eq!(post(&author, "/prove", one).unwrap()["questions"], 0);

    // A preview writes nothing, and nobody else sees the draft.
    let count = |what: &'static str| sqlx::query_scalar::<_, i64>(what).fetch_one(&setup.pool);
    let before = count("SELECT count(*) FROM version").await.unwrap();
    let wrong = CHAPTER.replace("returns uint32(2 * n)", "returns uint32(3 * n)");
    let preview = post(&author, "/look", json!({ "chapter": "c", "text": wrong })).unwrap();
    assert!(preview.to_string().contains("3 * n"));
    assert_eq!(count("SELECT count(*) FROM version").await.unwrap(), before);
    post(&author, "/chapters/c", json!({ "from": from, "text": wrong })).unwrap();
    for user in ["viewer", "approver", "admin"] {
        for body in [json!({ "chapter": "c", "drafts": true }), json!({ "chapter": "c" })] {
            let seen = post(&setup.client(user), "/look", body).unwrap();
            assert!(!seen.to_string().contains("3 * n"), "{user}");
        }
    }
    let duplicate = format!("{CHAPTER}\n```stemma\ndefine largest = 1\n```\n");
    let refused = post(&author, "/look", json!({ "chapter": "c", "text": duplicate }));
    let Err(Error::Refused(400, message)) = refused else { panic!("{refused:?}") };
    assert!(message.to_string().contains("already"), "{message}");

    // The proofs are about the draft, and the commit keeps its own state.
    post(&author, "/prove", json!({ "chapter": "c", "drafts": true })).unwrap();
    assert!(setup.worker(&["--once"]).0.wait().unwrap().success());
    let mine = post(&author, "/look", json!({ "drafts": true })).unwrap();
    assert_eq!(verdict(&mine, "doubled"), "refuted");
    assert_eq!(verdict(&setup.status(), "doubled"), "unchecked");
    assert_eq!(verdict(&setup.status(), "ring.before"), "proved", "the same question");
}
