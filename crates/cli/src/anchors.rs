//! `stemma anchors`: replays git history and reports how anchors fare.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use clap::Args;
use stemma_core::ast::{Package, Symbol, SymbolKind};
use stemma_store::anchor::{Outcome, resolve};

use crate::ingest::run_adapter;
use crate::{Result, files};

#[derive(Args)]
pub struct Anchors {
    /// The commits to replay, as FROM..TO. Merges are followed on their main side
    #[arg(long, value_name = "FROM..TO")]
    history: String,
    /// The repository. It is only read: commits are checked out in a copy
    #[arg(long)]
    repository: PathBuf,
    #[arg(long)]
    adapter: String,
    /// A command that writes the adapter's configuration for one commit. It gets
    /// the checkout in STEMMA_CHECKOUT, an empty directory for its own files in
    /// STEMMA_WORK, and the file to write in STEMMA_CONFIG
    #[arg(long, value_name = "COMMAND")]
    configure: String,
    /// Where to keep the copy and the packages
    #[arg(long)]
    work: PathBuf,
    /// Also write every anchor to a file, one per line, separated by tabs
    #[arg(long)]
    details: Option<PathBuf>,
}

const KINDS: [(SymbolKind, &str); 5] = [
    (SymbolKind::Function, "functions"),
    (SymbolKind::Loop, "loops"),
    (SymbolKind::Type, "types"),
    (SymbolKind::Field, "fields"),
    (SymbolKind::Global, "globals"),
];
const OUTCOMES: [Outcome; 4] =
    [Outcome::Matched, Outcome::Moved, Outcome::Changed, Outcome::Orphaned];

type Counts = BTreeMap<(SymbolKind, Outcome), usize>;

impl Anchors {
    pub fn run(self) -> Result {
        let Some((from, to)) = self.history.split_once("..") else {
            return Err("the history is written FROM..TO".into());
        };
        let list = ["rev-list", "--first-parent", "--reverse"];
        let later = git(&self.repository, &[&list[..], &[&format!("{from}..{to}")]].concat())?;
        let commit = format!("{from}^{{commit}}");
        let first = git(&self.repository, &["rev-parse", "--verify", &commit])?;
        let commits: Vec<String> = first.lines().chain(later.lines()).map(str::to_string).collect();

        std::fs::create_dir_all(&self.work)?;
        let work = self.work.canonicalize()?;
        let checkout = work.join("checkout");
        if !checkout.exists() {
            let source = self.repository.canonicalize()?;
            let arguments = ["clone", "--quiet", "--shared", "--no-checkout"].map(Into::into);
            let paths = [source.into_os_string(), checkout.clone().into_os_string()];
            run(Command::new("git").args(arguments.iter().chain(&paths)))?;
        }

        let mut totals = Counts::new();
        let mut details = String::from("from\tto\tkind\toutcome\tname\told\tnew\told id\tnew id\n");
        let mut failed = 0;
        let mut previous: Option<(String, Package)> = None;
        for commit in &commits {
            let title = git(&self.repository, &["log", "-1", "--format=%h %cs %s", commit])?;
            let title = title.trim();
            let package = match self.package(&work, &checkout, commit) {
                Ok(package) => package,
                Err(error) => {
                    failed += 1;
                    println!("{title}\n  left out: {error}\n");
                    continue;
                }
            };
            println!("{title}");
            if let Some((old_commit, old)) = &previous {
                let counts = compare(old, &package, (old_commit, commit), &mut details);
                print!("{}", table(&counts));
                counts.into_iter().for_each(|(key, n)| *totals.entry(key).or_default() += n);
            }
            println!();
            previous = Some((commit.clone(), package));
        }
        println!("all steps together\n{}", table(&totals));
        if failed > 0 {
            println!("{failed} of {} commits were left out", commits.len());
        }
        if let Some(path) = &self.details {
            std::fs::write(path, details)?;
        }
        Ok(true)
    }

    fn package(&self, work: &Path, checkout: &Path, commit: &str) -> Result<Package> {
        git(checkout, &["checkout", "--quiet", "--detach", "--force", commit])?;
        let own = work.join(commit);
        std::fs::create_dir_all(&own)?;
        let (config, out) = (own.join("ingest.json"), own.join("package.corepkg"));
        let mut configure = Command::new("sh");
        configure.arg("-c").arg(&self.configure);
        configure.env("STEMMA_CHECKOUT", checkout).env("STEMMA_WORK", &own);
        run(configure.env("STEMMA_CONFIG", &config))?;
        run_adapter(&self.adapter, &config, &out, None)?;
        Ok(files::package(&out)?.0)
    }
}

fn run(command: &mut Command) -> Result<String> {
    let output = command.stderr(std::process::Stdio::inherit()).output()?;
    match output.status.success() {
        true => Ok(String::from_utf8(output.stdout)?),
        false => Err(format!("{:?} failed: {}", command.get_program(), output.status).into()),
    }
}

fn git(directory: &Path, arguments: &[&str]) -> Result<String> {
    run(Command::new("git").arg("-C").arg(directory).args(arguments))
}

/// Only the project's own symbols are anchors: other repositories, whose files
/// start with `@`, have a history of their own.
fn compare(old: &Package, new: &Package, commits: (&str, &str), details: &mut String) -> Counts {
    let place = |s: &Symbol| format!("{}:{}", s.location.file, s.location.begin.line);
    let mut counts = Counts::new();
    for r in resolve(old, new).iter().filter(|r| !r.old.location.file.starts_with('@')) {
        *counts.entry((r.old.kind, r.outcome)).or_default() += 1;
        let (new_place, new_id) = r.new.map_or_else(Default::default, |s| (place(s), &s.id[..]));
        let name = if r.old.kind == SymbolKind::Loop { &r.old.id } else { &r.old.name };
        let (from, to) = (&commits.0[..7], &commits.1[..7]);
        let (kind, outcome, old_place, old_id) = (r.old.kind, r.outcome, place(r.old), &r.old.id);
        let line = format!(
            "{from}\t{to}\t{kind:?}\t{outcome:?}\t{name}\t{old_place}\t{new_place}\t{old_id}\t{new_id}"
        );
        writeln!(details, "{line}").expect("writing to a string does not fail");
    }
    counts
}

fn table(counts: &Counts) -> String {
    let mut out =
        String::from("              total  matched    moved  changed orphaned  matched\n");
    for (kind, name) in KINDS {
        let row = OUTCOMES.map(|o| counts.get(&(kind, o)).copied().unwrap_or(0));
        let total: usize = row.iter().sum();
        if total == 0 {
            continue;
        }
        let [matched, moved, changed, orphaned] = row;
        let percent = 100.0 * matched as f64 / total as f64;
        out += &format!(
            "  {name:<10} {total:>6} {matched:>8} {moved:>8} {changed:>8} {orphaned:>8} {percent:>7.1}%\n"
        );
    }
    out
}
