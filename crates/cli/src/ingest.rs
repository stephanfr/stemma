//! `stemma ingest`: runs an adapter and checks what it wrote.

use std::path::{Path, PathBuf};
use std::process::Command;

use clap::Args;

use crate::remote::Target;
use crate::sources::Sources;
use crate::{Result, files};

#[derive(Args)]
pub struct Ingest {
    /// The adapter program, or a language: `cpp` stands for `stemma-adapter-cpp`,
    /// found beside this program or on the PATH
    #[arg(long)]
    adapter: String,
    /// The adapter's configuration, which depends on the language
    #[arg(long)]
    config: PathBuf,
    /// The package to write
    #[arg(long)]
    out: PathBuf,
    /// Also write the compiler's code as text, for `stemma show`
    #[arg(long)]
    listing: Option<PathBuf>,
    /// Also send the package to the server, as WORKSPACE/REPO
    #[arg(long, value_name = "WORKSPACE/REPO")]
    send: Option<Target>,
    #[command(flatten)]
    sources: Sources,
}

impl Ingest {
    pub fn run(self) -> Result {
        if self.send.is_none() && !self.sources.is_empty() {
            return Err("`--source` needs `--send`".into());
        }
        run_adapter(&self.adapter, &self.config, &self.out, self.listing.as_deref())?;
        let (package, bytes) = files::package(&self.out)?;
        println!(
            "{}: valid, {} symbols, {} types, {} programs, {} gaps",
            self.out.display(),
            package.symbols.len(),
            package.types.len(),
            package.programs.len(),
            package.gaps.len()
        );
        if let Some(listing) = &self.listing {
            files::listing(listing, &self.out)?;
            println!("{}: valid", listing.display());
        }
        if let Some(target) = &self.send {
            target.send(&bytes)?;
            self.sources.send(target, &package)?;
        }
        Ok(true)
    }
}

/// The command that starts an adapter.
pub fn adapter(adapter: &str) -> Result<Command> {
    if adapter.contains('/') {
        return Ok(Command::new(adapter));
    }
    let name = format!("stemma-adapter-{adapter}");
    let beside = std::env::current_exe()?.with_file_name(&name);
    Ok(if beside.exists() { Command::new(beside) } else { Command::new(name) })
}

/// Runs an adapter. What it wrote is not checked yet.
pub fn run_adapter(name: &str, config: &Path, out: &Path, listing: Option<&Path>) -> Result<()> {
    let mut command = adapter(name)?;
    command.arg("ingest").arg("--config").arg(config).arg("--out").arg(out);
    if let Some(listing) = listing {
        command.arg("--listing").arg(listing);
    }
    finish(name, command)
}

/// The same, but with the changes that facts allow. The adapter writes the
/// facts again, with what it filled in.
pub fn changed(name: &str, config: &Path, out: &Path, facts: &Path, made: &Path) -> Result<()> {
    let mut command = adapter(name)?;
    command.arg("ingest").arg("--config").arg(config).arg("--out").arg(out);
    command.arg("--facts").arg(facts).arg("--facts-out").arg(made);
    finish(name, command)
}

fn finish(name: &str, mut command: Command) -> Result<()> {
    let status = command.status().map_err(|e| format!("{name}: {e}"))?;
    match status.success() {
        true => Ok(()),
        false => Err(format!("{name} failed: {status}").into()),
    }
}
