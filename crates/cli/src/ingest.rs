//! `stemma ingest`: runs an adapter and checks what it wrote.

use std::path::{Path, PathBuf};
use std::process::Command;

use clap::Args;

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
}

impl Ingest {
    pub fn run(self) -> Result {
        run_adapter(&self.adapter, &self.config, &self.out, self.listing.as_deref())?;
        let (package, _) = files::package(&self.out)?;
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
        Ok(true)
    }
}

/// Runs an adapter. What it wrote is not checked yet.
pub fn run_adapter(adapter: &str, config: &Path, out: &Path, listing: Option<&Path>) -> Result<()> {
    let program = match adapter.contains('/') {
        true => PathBuf::from(adapter),
        false => {
            let name = format!("stemma-adapter-{adapter}");
            let beside = std::env::current_exe()?.with_file_name(&name);
            if beside.exists() { beside } else { name.into() }
        }
    };
    let mut command = Command::new(&program);
    command.arg("ingest").arg("--config").arg(config).arg("--out").arg(out);
    if let Some(listing) = listing {
        command.arg("--listing").arg(listing);
    }
    let status = command.status().map_err(|e| format!("{}: {e}", program.display()))?;
    match status.success() {
        true => Ok(()),
        false => Err(format!("{} failed: {status}", program.display()).into()),
    }
}
