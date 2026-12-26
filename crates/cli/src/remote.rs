//! The commands that talk to a server.

use std::io::{BufRead, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Duration;

use clap::{Args, Subcommand};
use serde_json::{Value as Json, json};
use stemma_spec::resolve::Definitions;
use stemma_spec::syntax::Item;
use stemma_spec::{Place, english, parse};
use stemma_worker::client::{Client, Error, escaped};

use crate::Result;
use crate::session::Session;

fn text<'a>(value: &'a Json, key: &str) -> &'a str {
    value[key].as_str().unwrap_or("")
}

fn list(value: &Json) -> impl Iterator<Item = &Json> {
    value.as_array().into_iter().flatten()
}

#[derive(Args)]
pub struct SignIn {
    #[arg(default_value = "http://localhost:7300")]
    server: String,
    #[arg(long)]
    email: String,
}

impl SignIn {
    pub fn run(self) -> Result {
        let client = Client::new(&self.server, None)?;
        let password = read_password()?;
        let body = json!({ "email": self.email, "password": password });
        let answer = client.post_json("/sign-in", &body)?;
        let mut session = Session::load()?;
        session.sign_in(client.base(), text(&answer, "token"));
        session.save()?;
        println!("signed in for {} hours", answer["hours"]);
        Ok(true)
    }
}

fn read_password() -> Result<String> {
    // If this fails, the password shows while it is typed, and nothing else.
    let echo = |how| drop(std::process::Command::new("stty").arg(how).status());
    let terminal = std::io::stdin().is_terminal();
    if terminal {
        eprint!("Password: ");
        echo("-echo");
    }
    let mut line = String::new();
    let read = std::io::stdin().lock().read_line(&mut line);
    if terminal {
        echo("echo");
        eprintln!();
    }
    read?;
    Ok(line.trim_end_matches(['\r', '\n']).into())
}

pub fn sign_out() -> Result {
    let mut session = Session::load()?;
    let done = session.client()?.post_json("/sign-out", &json!({}));
    session.sign_out();
    session.save()?;
    match done {
        // The session had ended already.
        Ok(_) | Err(Error::Refused(401, _)) => Ok(true),
        Err(error) => Err(error.into()),
    }
}

/// A workspace and one of its repositories.
#[derive(Debug, Clone)]
pub struct Target {
    workspace: String,
    repo: String,
}

impl FromStr for Target {
    type Err = String;

    fn from_str(text: &str) -> std::result::Result<Self, String> {
        match text.split_once('/') {
            Some((w, r)) if !w.is_empty() && !r.is_empty() => {
                Ok(Target { workspace: w.into(), repo: r.into() })
            }
            _ => Err("expected WORKSPACE/REPO".into()),
        }
    }
}

impl Target {
    pub fn send(&self, package: &[u8]) -> Result<()> {
        let (w, r) = (escaped(&self.workspace), escaped(&self.repo));
        let client = Session::load()?.client()?;
        let answer = client.post(&format!("/workspaces/{w}/packages/{r}"), package)?;
        let answer: Json = serde_json::from_slice(&answer)?;
        println!("sent, for revision {} of {}", text(&answer, "revision"), self.repo);
        Ok(())
    }

    /// Source files, for reading beside the contracts.
    pub fn send_sources(&self, revision: &str, files: &Json) -> Result<()> {
        let (w, r) = (escaped(&self.workspace), escaped(&self.repo));
        let body = json!({ "revision": revision, "files": files });
        let client = Session::load()?.client()?;
        let answer = client.post_json(&format!("/workspaces/{w}/sources/{r}"), &body)?;
        println!("sent {} source files", answer["files"]);
        Ok(())
    }
}

#[derive(Subcommand)]
pub enum Workspace {
    /// The workspaces you belong to
    List,
    Members {
        workspace: String,
    },
    /// Add a member or change their role (for admins)
    SetMember {
        workspace: String,
        email: String,
        /// viewer, author, approver or admin
        role: String,
    },
    /// Remove a member (for admins)
    RemoveMember {
        workspace: String,
        email: String,
    },
    Repos {
        workspace: String,
    },
    /// Add a repository of code (for admins)
    AddRepo {
        workspace: String,
        name: String,
        url: String,
    },
}

impl Workspace {
    pub fn run(self) -> Result {
        let client = Session::load()?.client()?;
        let path = |w: &str, rest: &str| format!("/workspaces/{}/{rest}", escaped(w));
        match self {
            Workspace::List => {
                let answer = client.get_json("/workspaces")?;
                println!("signed in as {}", text(&answer, "email"));
                for w in list(&answer["workspaces"]) {
                    println!("{:<10} {}", text(w, "role"), text(w, "name"));
                }
            }
            Workspace::Members { workspace } => {
                for m in list(&client.get_json(&path(&workspace, "members"))?) {
                    println!("{:<10} {}  {}", text(m, "role"), text(m, "email"), text(m, "name"));
                }
            }
            Workspace::SetMember { workspace, email, role } => {
                let body = json!({ "email": email, "role": role });
                client.post_json(&path(&workspace, "members"), &body)?;
            }
            Workspace::RemoveMember { workspace, email } => {
                let body = json!({ "email": email, "role": null });
                client.post_json(&path(&workspace, "members"), &body)?;
            }
            Workspace::Repos { workspace } => {
                for r in list(&client.get_json(&path(&workspace, "repos"))?) {
                    println!("{}  {}", text(r, "name"), text(r, "url"));
                }
            }
            Workspace::AddRepo { workspace, name, url } => {
                client
                    .post_json(&path(&workspace, "repos"), &json!({ "name": name, "url": url }))?;
            }
        }
        Ok(true)
    }
}

/// Which branch a command is about.
#[derive(Args)]
pub struct At {
    #[arg(long, short)]
    workspace: String,
    #[arg(long, short, default_value = "main")]
    branch: String,
}

struct Branch {
    client: Client,
    session: Session,
    workspace: String,
    name: String,
    /// The branch in the session file.
    key: String,
}

impl At {
    fn open(self) -> Result<Branch> {
        let session = Session::load()?;
        let key = format!("{}/{}", self.workspace, self.branch);
        let (workspace, name) = (self.workspace, self.branch);
        Ok(Branch { client: session.client()?, session, workspace, name, key })
    }
}

impl Branch {
    fn path(&self, rest: &str) -> String {
        format!("/workspaces/{}/branches/{}/{rest}", escaped(&self.workspace), escaped(&self.name))
    }

    fn get(&self, rest: &str) -> Result<Json> {
        Ok(self.client.get_json(&self.path(rest))?)
    }

    fn post(&self, rest: &str, body: &Json) -> Result<Json> {
        self.client.post_json(&self.path(rest), body).map_err(|e| explained(e).into())
    }

    fn head(&self) -> Result<Json> {
        self.get("chapters")
    }

    fn has_drafts(&self) -> Result<bool> {
        Ok(list(&self.get("drafts")?).next().is_some())
    }

    /// The commit that the drafts start from, or the newest one.
    fn from(&self) -> Result<String> {
        match self.session.from(&self.key) {
            Some(from) if self.has_drafts()? => Ok(from),
            _ => Ok(text(&self.head()?, "commit").into()),
        }
    }

    fn read(&mut self, chapter: &str) -> Result<String> {
        let from = self.from()?;
        let answer = self.get(&format!("chapters/{}?from={from}", escaped(chapter)))?;
        self.session.set_from(&self.key, &from);
        self.session.set_read_at(&self.key, chapter, &from);
        self.session.save()?;
        Ok(text(&answer, "text").into())
    }

    /// `None` removes the chapter.
    fn write(&mut self, chapter: &str, new: Option<&str>) -> Result<()> {
        let head = self.head()?;
        let read_at = self.session.read_at(&self.key, chapter);
        let drafts = self.has_drafts()?;
        let from = match (read_at, drafts) {
            (Some(read), false) => read,
            (Some(read), true) if self.session.from(&self.key).as_ref() == Some(&read) => read,
            (Some(_), true) => {
                return Err("your other drafts start from another commit than this chapter; get \
                            the chapter again and repeat your edit"
                    .into());
            }
            (None, _) => {
                let from = self.from()?;
                let there = list(&head["chapters"]).any(|c| c == chapter)
                    || self.get(&format!("chapters/{}?from={from}", escaped(chapter))).is_ok();
                if there {
                    return Err(format!(
                        "there is a chapter {chapter}; get it first, so that no edit of others \
                         gets lost"
                    )
                    .into());
                }
                from
            }
        };
        let body = match new {
            Some(new) => json!({ "from": from, "text": new }),
            None => json!({ "from": from, "remove": true }),
        };
        let changes = self.post(&format!("chapters/{}", escaped(chapter)), &body)?;
        self.session.set_from(&self.key, &from);
        self.session.set_read_at(&self.key, chapter, &from);
        self.session.save()?;
        summary("your drafts change", &changes);
        Ok(())
    }
}

/// Adds what the user can do about it.
fn explained(error: Error) -> String {
    let mut message = error.to_string();
    if let Error::Refused(_, answer) = &error {
        for c in list(&answer["conflicts"]) {
            message +=
                &format!("\n\n{} {} ({})", text(c, "kind"), text(c, "name"), text(c, "item"));
            for side in ["base", "ours", "theirs"] {
                message += &format!("\n  {side}:\n{}", indented(&c[side]));
            }
        }
        if answer["conflicts"].is_array() {
            message += "\n\nnothing was written; repeat this with --take ITEM=ours or \
                        --take ITEM=theirs for each";
        } else if answer["now"].is_string() {
            message += "\nnothing was written, and your drafts are kept; run `stemma spec update` \
                        and commit again";
        }
    }
    message
}

fn indented(version: &Json) -> String {
    let text = match (version["text"].as_str(), &version["items"]) {
        (Some(text), _) => text.trim_end().to_string(),
        (None, Json::Number(n)) => format!("(a chapter of {n} items)"),
        _ => "(not there)".into(),
    };
    text.lines().map(|l| format!("    {l}")).collect::<Vec<_>>().join("\n")
}

fn summary(what: &str, changes: &Json) {
    println!("{what}{}", if list(changes).next().is_none() { " nothing" } else { ":" });
    for c in list(changes) {
        let how = match (c["old"].is_null(), c["new"].is_null()) {
            (true, _) => "new",
            (_, true) => "removed",
            _ => "changed",
        };
        println!("  {how:<8} {:<10} {}", text(c, "kind"), text(c, "name"));
    }
}

fn details(changes: &Json) {
    for c in list(changes) {
        println!("{} {}  ({})", text(c, "kind"), text(c, "name"), text(c, "item"));
        for (sign, side) in [('-', "old"), ('+', "new")] {
            for line in text(&c[side], "text").trim_end().lines() {
                println!("  {sign} {line}");
            }
        }
    }
}

/// `ITEM=ours`
fn choice(text: &str) -> std::result::Result<(String, String), String> {
    match text.split_once('=') {
        Some((item, side @ ("ours" | "theirs"))) => Ok((item.into(), side.into())),
        _ => Err("expected ITEM=ours or ITEM=theirs".into()),
    }
}

/// `REPO=REVISION`
fn revision(text: &str) -> std::result::Result<(String, String), String> {
    let (repo, sha) = text.split_once('=').ok_or("expected REPO=REVISION")?;
    Ok((repo.into(), sha.into()))
}

fn object(pairs: Vec<(String, String)>) -> Json {
    Json::Object(pairs.into_iter().map(|(k, v)| (k, v.into())).collect())
}

#[derive(Subcommand)]
pub enum Spec {
    /// The chapters on a branch
    List {
        #[command(flatten)]
        at: At,
    },
    /// Read a chapter, with your drafts in it
    Get {
        chapter: String,
        /// Write it here instead of to the terminal
        #[arg(long)]
        out: Option<PathBuf>,
        #[command(flatten)]
        at: At,
    },
    /// Keep a new text of a chapter as your draft, which nobody else sees
    Put {
        chapter: String,
        file: PathBuf,
        #[command(flatten)]
        at: At,
    },
    /// Edit a chapter with the program that EDITOR names
    Edit {
        chapter: String,
        #[command(flatten)]
        at: At,
    },
    /// Remove a chapter, as a draft
    Remove {
        chapter: String,
        #[command(flatten)]
        at: At,
    },
    /// What your drafts change
    Drafts {
        #[command(flatten)]
        at: At,
    },
    /// Throw your drafts away
    Discard {
        /// Only this one
        #[arg(long, conflicts_with = "all", required_unless_present = "all")]
        item: Option<String>,
        #[arg(long)]
        all: bool,
        #[command(flatten)]
        at: At,
    },
    /// Commit your drafts
    Commit {
        #[arg(long, short)]
        message: String,
        /// The revision of the code that the specs are about from now on
        #[arg(long, value_name = "REPO=REVISION", value_parser = revision)]
        code: Vec<(String, String)>,
        #[command(flatten)]
        at: At,
    },
    /// Put your drafts on top of what others have committed since
    Update {
        /// Where both changed an item: `ours` is your draft
        #[arg(long, value_name = "ITEM=ours|theirs", value_parser = choice)]
        take: Vec<(String, String)>,
        #[command(flatten)]
        at: At,
    },
    /// Create a branch where the one given by --branch is now
    Branch {
        name: String,
        #[command(flatten)]
        at: At,
    },
    /// The branches of a workspace
    Branches {
        #[arg(long, short)]
        workspace: String,
    },
    /// Merge another branch into this one
    Merge {
        source: String,
        #[arg(long, short)]
        message: Option<String>,
        /// Where both changed an item: `ours` is the branch that receives it
        #[arg(long, value_name = "ITEM=ours|theirs", value_parser = choice)]
        take: Vec<(String, String)>,
        #[command(flatten)]
        at: At,
    },
    /// The commits of a branch, the newest first
    Log {
        #[command(flatten)]
        at: At,
    },
    /// What differs between two branches or commits
    Diff {
        old: String,
        new: String,
        #[arg(long, short)]
        workspace: String,
    },
    /// Write all chapters as text, for reading. They are never read back
    Export {
        /// The directory to write to
        #[arg(long)]
        out: PathBuf,
        #[command(flatten)]
        at: At,
    },
}

impl Spec {
    pub fn run(self) -> Result {
        match self {
            Spec::List { at } => {
                for name in list(&at.open()?.head()?["chapters"]) {
                    println!("{}", name.as_str().unwrap_or(""));
                }
            }
            Spec::Get { chapter, out, at } => {
                let text = at.open()?.read(&chapter)?;
                match out {
                    Some(file) => {
                        std::fs::write(&file, text)
                            .map_err(|e| format!("{}: {e}", file.display()))?;
                    }
                    None => print!("{text}"),
                }
            }
            Spec::Put { chapter, file, at } => {
                at.open()?.write(&chapter, Some(&read_file(&file)?))?;
            }
            Spec::Edit { chapter, at } => return edit(&chapter, at),
            Spec::Remove { chapter, at } => at.open()?.write(&chapter, None)?,
            Spec::Drafts { at } => details(&at.open()?.get("drafts")?),
            Spec::Discard { item, all, at } => {
                let answer = at.open()?.post("discard", &json!({ "item": item, "all": all }))?;
                println!("{} thrown away", answer["discarded"]);
            }
            Spec::Commit { message, code, at } => {
                let mut branch = at.open()?;
                let from = branch.from()?;
                let body = json!({ "from": from, "message": message, "code": object(code) });
                let answer = branch.post("commit", &body)?;
                let commit = text(&answer, "commit");
                branch.session.committed(&branch.key, &from, commit);
                branch.session.save()?;
                println!("committed {commit}");
            }
            Spec::Update { take, at } => {
                let mut branch = at.open()?;
                let from = branch.from()?;
                let body = json!({ "from": from, "choices": object(take) });
                let answer = branch.post("update", &body)?;
                let now = text(&answer, "commit");
                branch.session.set_from(&branch.key, now);
                branch.session.save()?;
                if now != from {
                    println!("your drafts are on top of {now} now");
                    println!("get the chapters again before you edit them further");
                }
            }
            Spec::Branch { name, at } => {
                let branch = at.open()?;
                let path = format!("/workspaces/{}/branches", escaped(&branch.workspace));
                let body = json!({ "name": name, "from": branch.name });
                branch.client.post_json(&path, &body)?;
            }
            Spec::Branches { workspace } => {
                let client = Session::load()?.client()?;
                let path = format!("/workspaces/{}/branches", escaped(&workspace));
                for b in list(&client.get_json(&path)?) {
                    println!("{}  {}", text(b, "commit"), text(b, "name"));
                }
            }
            Spec::Merge { source, message, take, at } => {
                let branch = at.open()?;
                let from = text(&branch.head()?, "commit").to_string();
                let message = message.unwrap_or_else(|| format!("Merge {source}"));
                let body = json!({
                    "from": from, "source": source, "message": message, "choices": object(take),
                });
                println!("committed {}", text(&branch.post("merge", &body)?, "commit"));
            }
            Spec::Log { at } => {
                for c in list(&at.open()?.get("log")?) {
                    println!(
                        "{}  {}  {}",
                        text(c, "commit"),
                        text(c, "created"),
                        text(c, "author")
                    );
                    for (repo, revision) in c["code"].as_object().into_iter().flatten() {
                        println!("    code: {repo} {}", revision.as_str().unwrap_or(""));
                    }
                    text(c, "message").lines().for_each(|l| println!("    {l}"));
                }
            }
            Spec::Diff { old, new, workspace } => {
                let client = Session::load()?.client()?;
                let (w, old, new) = (escaped(&workspace), escaped(&old), escaped(&new));
                details(&client.get_json(&format!("/workspaces/{w}/diff?old={old}&new={new}"))?);
            }
            Spec::Export { out, at } => {
                let answer = at.open()?.get("export")?;
                std::fs::create_dir_all(&out)?;
                for (name, text) in answer["chapters"].as_object().into_iter().flatten() {
                    // The server allows no other names, but this is where files are written.
                    if !name.chars().all(|c| c.is_ascii_alphanumeric() || "-_.".contains(c)) {
                        return Err(format!("{name:?} cannot be the name of a file").into());
                    }
                    let file = out.join(format!("{name}.md"));
                    std::fs::write(&file, text.as_str().unwrap_or(""))?;
                    println!("{}", file.display());
                }
            }
        }
        Ok(true)
    }
}

fn read_file(file: &Path) -> Result<String> {
    std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()).into())
}

fn edit(chapter: &str, at: At) -> Result {
    let editor = std::env::var("EDITOR").map_err(|_| "set EDITOR to the program to use")?;
    let mut branch = at.open()?;
    let there = list(&branch.head()?["chapters"]).any(|c| c == chapter);
    let old = if there { branch.read(chapter)? } else { String::new() };
    let file = std::env::temp_dir().join(format!("stemma-{chapter}-{}.md", std::process::id()));
    std::fs::write(&file, &old)?;
    let status = std::process::Command::new(&editor).arg(&file).status()?;
    let new = read_file(&file)?;
    let done = match status.success() {
        true if new == old => {
            println!("nothing changed");
            Ok(())
        }
        true => branch.write(chapter, Some(&new)),
        false => Err(format!("{editor} ended with {status}").into()),
    };
    if let Err(error) = done {
        return Err(format!("{error}\nyour text is still in {}", file.display()).into());
    }
    std::fs::remove_file(&file)?;
    Ok(true)
}

#[derive(Args)]
pub struct Prove {
    /// Also ask again about what ended without an answer
    #[arg(long)]
    again: bool,
    /// Wait for the answers and show them
    #[arg(long)]
    wait: bool,
    #[command(flatten)]
    at: At,
}

impl Prove {
    pub fn run(self) -> Result {
        let branch = self.at.open()?;
        let answer = branch.post("prove", &json!({ "again": self.again }))?;
        let known =
            answer["questions"].as_u64().unwrap_or(0) - answer["queued"].as_u64().unwrap_or(0);
        println!("{} new proofs queued, {known} known or queued before", answer["queued"]);
        if !self.wait {
            return Ok(true);
        }
        loop {
            let status = branch.get("status")?;
            let waiting = |all: &Json| list(all).any(|f| f["verdict"] == "waiting");
            if !waiting(&status["functions"]) && !waiting(&status["items"]) {
                return Ok(show(&status, false));
            }
            std::thread::sleep(Duration::from_millis(500));
        }
    }
}

#[derive(Args)]
pub struct Status {
    /// List every function, not only those with a contract or a problem
    #[arg(long)]
    all: bool,
    #[command(flatten)]
    at: At,
}

impl Status {
    pub fn run(self) -> Result {
        Ok(show(&self.at.open()?.get("status")?, self.all))
    }
}

/// Prints a report. `true` if every contract is proved or openly assumed, each
/// requirement rests on such contracts or is openly not met, and
/// nothing is refuted or undecided.
fn show(status: &Json, all: bool) -> bool {
    let mut fine = list(&status["warnings"]).next().is_none();
    for warning in list(&status["warnings"]) {
        println!("{}", warning.as_str().unwrap_or(""));
    }
    let lines = |of: &Json| {
        list(&of["lines"]).for_each(|l| println!("    {}", l.as_str().unwrap_or("")));
    };
    for item in list(&status["items"]) {
        let verdict = item["verdict"].as_str();
        fine &= matches!(verdict, None | Some("proved" | "assumed" | "unmet"));
        println!("{:<12} {} ({})", verdict.unwrap_or(""), text(item, "name"), text(item, "place"));
        lines(item);
        // What is claimed about a loop is proved, and nobody has to approve it.
        if item["kind"] == "loop_invariant" {
            continue;
        }
        for a in list(&item["approvals"]) {
            let own = if a["own"] == true { ", who also wrote a part of it" } else { "" };
            println!("    approved by {}{own}", text(a, "by"));
        }
        if list(&item["approvals"]).next().is_none() {
            let lapsed = item["lapsed"] == true;
            println!("    {}", if lapsed { "the approval has lapsed" } else { "not approved" });
        }
        if item["reworded"] == true {
            println!("    the text beside it has changed since it was approved");
        }
    }
    let mut counts = std::collections::BTreeMap::new();
    for f in list(&status["functions"]) {
        let verdict = text(f, "verdict");
        *counts.entry(verdict.to_string()).or_insert(0) += 1;
        let bad = matches!(verdict, "refuted" | "unknown");
        fine &= !bad;
        if (bad && f["contract"].is_null()) || all {
            println!("{verdict:<12} {} ({})", text(f, "name"), text(f, "place"));
            lines(f);
        }
    }
    let counts: Vec<_> = counts.iter().map(|(verdict, n)| format!("{n} {verdict}")).collect();
    println!("functions: {}", if counts.is_empty() { "none".into() } else { counts.join(", ") });
    fine
}

/// The definition or contract that someone means by its name or ID.
fn find<'a>(status: &'a Json, wanted: &str) -> Result<&'a Json> {
    let by = |test: &dyn Fn(&str) -> bool| -> Vec<&Json> {
        list(&status["items"])
            .filter(|i| i["kind"] != "loop_invariant")
            .filter(|i| test(text(i, "name")) || text(i, "item") == wanted)
            .collect()
    };
    let exact = by(&|name| name == wanted);
    let found = if exact.is_empty() { by(&|name| name.contains(wanted)) } else { exact };
    match found[..] {
        [one] => Ok(one),
        [] => Err(format!("nothing is called {wanted:?}").into()),
        _ => {
            let names = found.iter().map(|i| format!("  {}  {}", text(i, "item"), text(i, "name")));
            let names: Vec<_> = names.collect();
            Err(format!("{wanted:?} can mean several:\n{}", names.join("\n")).into())
        }
    }
}

#[derive(Args)]
pub struct Approve {
    /// The name of a definition or contract, a part of it, or its ID
    name: String,
    #[command(flatten)]
    at: At,
}

impl Approve {
    /// Shows everything that the approval covers and asks. There is no way
    /// around the question.
    pub fn run(self) -> Result {
        let branch = self.at.open()?;
        let status = branch.get("status")?;
        let item = find(&status, &self.name)?;
        println!("{}\n", text(item, "text").trim());
        let used: Vec<&Json> = list(&item["uses"])
            .filter_map(|id| list(&status["items"]).find(|i| i["item"] == *id))
            .collect();
        if !used.is_empty() {
            println!("which uses\n");
            used.iter().for_each(|i| println!("{}\n", text(i, "text").trim()));
        }
        for line in restated(item, &used)? {
            println!("- {line}");
        }
        if let Some(verdict) = item["verdict"].as_str() {
            println!("\nAgainst the code: {verdict}");
            list(&item["lines"]).for_each(|l| println!("    {}", l.as_str().unwrap_or("")));
        }
        print!("\nDo you approve this? Type yes: ");
        std::io::stdout().flush()?;
        let mut answer = String::new();
        std::io::stdin().lock().read_line(&mut answer)?;
        if answer.trim() != "yes" {
            println!("not approved");
            return Ok(false);
        }
        let body = json!({ "items": { text(item, "item"): text(item, "closure") } });
        branch.post("approve", &body)?;
        println!("approved");
        Ok(true)
    }
}

/// In plain English, from the formal text.
fn restated(item: &Json, used: &[&Json]) -> Result<Vec<String>> {
    let mut items = vec![];
    for one in std::iter::once(&item).chain(used) {
        items.extend(parse(text(one, "text"), Place { line: 1, column: 1 })?);
    }
    let definitions = Definitions::new(&items)?;
    Ok(match &items[0] {
        Item::Define(d) => vec![english::definition(d, &definitions)],
        Item::Contract(c) => {
            let text = english::contract(c, &definitions.reached(&items[0]), &definitions);
            text.contract.into_iter().chain(text.definitions).collect()
        }
        Item::Loop(l) => {
            let text = english::a_loop(l, &definitions.reached(&items[0]), &definitions);
            text.contract.into_iter().chain(text.definitions).collect()
        }
        Item::Type(t) => {
            let text = english::a_type(t, &definitions.reached(&items[0]), &definitions);
            text.contract.into_iter().chain(text.definitions).collect()
        }
        Item::Requirement(r) => {
            let mut lines = english::requirement(r).contract;
            for item in &items[1..] {
                if let Item::Contract(c) = item {
                    let text = english::contract(c, &[], &definitions).contract.join(" ");
                    lines.push(format!("`{}`: {text}", c.function));
                }
            }
            lines
        }
    })
}

#[derive(Args)]
pub struct Withdraw {
    /// The name of a definition or contract, a part of it, or its ID
    name: String,
    #[command(flatten)]
    at: At,
}

impl Withdraw {
    pub fn run(self) -> Result {
        let branch = self.at.open()?;
        let status = branch.get("status")?;
        let item = find(&status, &self.name)?;
        let path = format!("/workspaces/{}/withdraw", escaped(&branch.workspace));
        let answer = branch.client.post_json(&path, &json!({ "item": item["item"] }))?;
        println!("{} approvals withdrawn", answer["withdrawn"]);
        Ok(true)
    }
}

#[derive(Args)]
pub struct Weave {
    chapter: String,
    /// The HTML file to write
    #[arg(long)]
    out: PathBuf,
    #[command(flatten)]
    at: At,
}

impl Weave {
    pub fn run(self) -> Result {
        let branch = self.at.open()?;
        let page = branch.client.get(&branch.path(&format!("weave/{}", escaped(&self.chapter))))?;
        std::fs::write(&self.out, page).map_err(|e| format!("{}: {e}", self.out.display()))?;
        println!("{}", self.out.display());
        Ok(true)
    }
}
