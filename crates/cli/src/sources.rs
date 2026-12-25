//! Sends the source files that a package names, so that people can read them on
//! the server.

use std::collections::BTreeSet;
use std::process::{Command, Output};

use clap::Args;
use serde_json::Value as Json;
use stemma_core::ast::Package;

use crate::Result;
use crate::remote::Target;

#[derive(Args)]
pub struct Sources {
    /// Also send the source files that the package names, from this git
    /// repository at the package's revision. NAME=DIRECTORY adds another one
    /// for the files that the package calls `@NAME/…`
    #[arg(long, value_name = "[NAME=]DIRECTORY")]
    source: Vec<String>,
}

impl Sources {
    pub fn is_empty(&self) -> bool {
        self.source.is_empty()
    }

    pub fn send(&self, target: &Target, package: &Package) -> Result<()> {
        if self.source.is_empty() {
            println!("no source code sent, so readers see only its place; `--source` sends it");
            return Ok(());
        }
        let named: BTreeSet<&str> =
            package.symbols.iter().map(|s| s.location.file.as_str()).collect();
        let mut files = serde_json::Map::new();
        for source in &self.source {
            let (name, directory) = source.split_once('=').unwrap_or(("", source));
            let revision = match name {
                "" => package.header.revision.clone(),
                name => other_revision(package, name),
            };
            let prefix = if name.is_empty() { String::new() } else { format!("@{name}/") };
            check(directory, &revision)?;
            let mut found = 0;
            for file in &named {
                let Some(path) = file.strip_prefix(prefix.as_str()) else { continue };
                if path.starts_with('@') {
                    continue;
                }
                // From git and not from the directory, which can have changed.
                if let Some(content) = blob(directory, &revision, path)? {
                    files.insert((*file).into(), Json::String(content));
                    found += 1;
                }
            }
            if found == 0 {
                println!("{directory} has none of the package's files at revision {revision}");
            }
        }
        target.send_sources(&package.header.revision, &Json::Object(files))
    }
}

/// An adapter can note among the build settings which revision of another
/// repository it has used. Otherwise the present one counts.
fn other_revision(package: &Package, name: &str) -> String {
    let key = format!("revision of {name}");
    let setting = package.header.build_config.iter().find(|(k, _)| *k == key);
    setting.map_or("HEAD".into(), |(_, revision)| revision.clone())
}

fn git(directory: &str, arguments: &[&str]) -> Result<Output> {
    let output = Command::new("git").arg("-C").arg(directory).args(arguments).output();
    output.map_err(|e| format!("git: {e}").into())
}

fn check(directory: &str, revision: &str) -> Result<()> {
    let commit = format!("{revision}^{{commit}}");
    let known = git(directory, &["rev-parse", "--verify", "-q", "--end-of-options", &commit])?;
    match known.status.success() {
        true => Ok(()),
        false => {
            Err(format!("{directory} is no git repository with the revision {revision}").into())
        }
    }
}

/// `None` if the revision does not have the file.
fn blob(directory: &str, revision: &str, path: &str) -> Result<Option<String>> {
    let output = git(directory, &["cat-file", "blob", &format!("{revision}:{path}")])?;
    // Only for reading, so other encodings do no harm.
    Ok(output.status.success().then(|| String::from_utf8_lossy(&output.stdout).into_owned()))
}
