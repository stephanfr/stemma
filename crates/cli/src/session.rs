//! What the command line remembers between calls: the server, the token, and
//! the commit that each chapter was read at.
//!
//! The last one matters. Someone who sends back an old copy of a chapter would
//! otherwise undo, without a word, what others have committed since.

use std::path::PathBuf;

use serde_json::{Value as Json, json};
use stemma_worker::client::Client;

use crate::Result;

pub struct Session {
    file: PathBuf,
    data: Json,
}

fn file() -> Result<PathBuf> {
    let set = |name: &str| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(file) = set("STEMMA_SESSION") {
        return Ok(file);
    }
    let config = set("XDG_CONFIG_HOME").or_else(|| Some(set("HOME")?.join(".config")));
    Ok(config.ok_or("neither HOME nor XDG_CONFIG_HOME is set")?.join("stemma/session.json"))
}

impl Session {
    pub fn load() -> Result<Session> {
        let file = file()?;
        let text = match std::fs::read_to_string(&file) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => "{}".into(),
            Err(e) => return Err(format!("{}: {e}", file.display()).into()),
        };
        let data = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        Ok(Session { file, data })
    }

    /// Only the user may read it, since the token is in it.
    pub fn save(&self) -> Result<()> {
        use std::io::Write;
        use std::os::unix::fs::OpenOptionsExt;
        if let Some(directory) = self.file.parent() {
            std::fs::create_dir_all(directory)?;
        }
        // Whole or not at all.
        let part = self.file.with_extension(format!("part-{}", std::process::id()));
        let mut options = std::fs::OpenOptions::new();
        let mut new = options.write(true).create(true).truncate(true).mode(0o600).open(&part)?;
        writeln!(new, "{:#}", self.data)?;
        Ok(std::fs::rename(&part, &self.file)?)
    }

    pub fn sign_in(&mut self, server: &str, token: &str) {
        if self.data["server"] != server {
            self.data = json!({ "server": server });
        }
        self.data["token"] = token.into();
    }

    pub fn sign_out(&mut self) {
        self.data["token"] = Json::Null;
    }

    pub fn client(&self) -> Result<Client> {
        let (Some(server), Some(token)) =
            (self.data["server"].as_str(), self.data["token"].as_str())
        else {
            return Err("sign in first, with `stemma sign-in`".into());
        };
        Ok(Client::new(server, Some(token.into()))?)
    }

    fn branch(&self, branch: &str) -> &Json {
        &self.data["branches"][branch]
    }

    /// The commit that the drafts on a branch start from.
    pub fn from(&self, branch: &str) -> Option<String> {
        self.branch(branch)["from"].as_str().map(String::from)
    }

    /// The commit that a chapter was last read at.
    pub fn read_at(&self, branch: &str, chapter: &str) -> Option<String> {
        self.branch(branch)["chapters"][chapter].as_str().map(String::from)
    }

    pub fn set_from(&mut self, branch: &str, commit: &str) {
        self.data["branches"][branch]["from"] = commit.into();
    }

    pub fn set_read_at(&mut self, branch: &str, chapter: &str, commit: &str) {
        self.data["branches"][branch]["chapters"][chapter] = commit.into();
    }

    /// After a commit on top of `old`: it differs only by the user's own
    /// drafts, so the copies that were read at `old` are as good as new.
    pub fn committed(&mut self, branch: &str, old: &str, new: &str) {
        self.set_from(branch, new);
        if let Some(chapters) = self.data["branches"][branch]["chapters"].as_object_mut() {
            chapters.values_mut().filter(|c| **c == old).for_each(|c| *c = new.into());
        }
    }
}
