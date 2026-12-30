mod anchors;
mod check;
mod conformance;
mod diff;
mod facts;
mod files;
mod helpers;
mod ingest;
mod json;
mod remote;
mod replay;
mod session;
mod show;
mod sources;
mod specs;
mod times;

use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Parser, Subcommand};

/// `true` if the answer is yes: the packages are equal, the function was found.
type Result<T = bool> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Parser)]
#[command(name = "stemma", version, about = "Proves properties of unmodified source code")]
struct Args {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Run a language adapter and write its package to a file
    Ingest(ingest::Ingest),
    /// Replay a project's git history and report how anchors to its code fare
    Anchors(anchors::Anchors),
    /// Print a function's source lines beside the code compiled from them
    Show(show::Show),
    /// Prove that the checks in a package's functions cannot fail, and that the
    /// functions keep their contracts
    Check(check::Check),
    /// Prove that two versions of a function do the same, or show where they differ
    Diff(diff::Diff),
    /// Tell a release build which checks it can leave out
    #[command(subcommand)]
    Facts(facts::FactsCommand),
    /// Test an adapter, which must pass before its proofs count
    Conformance(conformance::Conformance),
    /// Sign in to a server. The password is read from standard input
    SignIn(remote::SignIn),
    /// End the session
    SignOut,
    /// List the workspaces you belong to, and manage their members
    #[command(subcommand)]
    Workspace(remote::Workspace),
    /// Read, edit and commit chapters on the server
    #[command(subcommand)]
    Spec(remote::Spec),
    /// Ask the server for the proofs that are missing
    Prove(remote::Prove),
    /// Show what is proved and approved on a branch
    Status(remote::Status),
    /// Approve a definition or contract, after reading it
    Approve(remote::Approve),
    /// Withdraw your approvals of a definition or contract
    Withdraw(remote::Withdraw),
    /// Write a chapter as an HTML page, with everything known about it
    Weave(remote::Weave),
    /// Work with Core packages (`.corepkg`) and their text form (`.core`)
    #[command(subcommand)]
    Package(PackageCommand),
}

#[derive(Subcommand)]
enum PackageCommand {
    /// Validate a package
    Check { file: PathBuf },
    /// Send a package to the server
    Send {
        file: PathBuf,
        /// The workspace and the repository, as WORKSPACE/REPO
        to: remote::Target,
        #[command(flatten)]
        sources: sources::Sources,
    },
    /// Print a package in text form
    Print { file: PathBuf },
    /// Compare the contents of two packages, each in either form
    Compare { left: PathBuf, right: PathBuf },
}

fn main() -> ExitCode {
    match run(Args::parse().command) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("stemma: {error}");
            ExitCode::from(2)
        }
    }
}

fn run(command: Command) -> Result {
    match command {
        Command::Ingest(command) => command.run(),
        Command::Show(command) => command.run(),
        Command::Anchors(command) => command.run(),
        Command::Check(command) => command.run(),
        Command::Diff(command) => command.run(),
        Command::Facts(command) => command.run(),
        Command::Conformance(command) => command.run(),
        Command::SignIn(command) => command.run(),
        Command::SignOut => remote::sign_out(),
        Command::Workspace(command) => command.run(),
        Command::Spec(command) => command.run(),
        Command::Prove(command) => command.run(),
        Command::Status(command) => command.run(),
        Command::Approve(command) => command.run(),
        Command::Withdraw(command) => command.run(),
        Command::Weave(command) => command.run(),
        Command::Package(command) => package(command),
    }
}

fn package(command: PackageCommand) -> Result {
    match command {
        PackageCommand::Check { file } => {
            files::package(&file)?;
            println!("{}: valid", file.display());
        }
        PackageCommand::Send { file, to, sources } => {
            let (package, _) = files::package(&file)?;
            to.send(&stemma_core::encode(&package))?;
            sources.send(&to, &package)?;
        }
        PackageCommand::Print { file } => {
            print!("{}", stemma_core::print(&files::package(&file)?.0))
        }
        PackageCommand::Compare { left, right } => {
            let (a, b) = (files::package(&left)?.0, files::package(&right)?.0);
            if a != b {
                let (a, b) = (stemma_core::print(&a), stemma_core::print(&b));
                let differs = |(_, (a, b)): &(usize, (&str, &str))| a != b;
                match a.lines().zip(b.lines()).enumerate().find(differs) {
                    Some((i, (a, b))) => {
                        println!("the packages differ at line {} of their text form:", i + 1);
                        println!("  {}: {a}\n  {}: {b}", left.display(), right.display());
                    }
                    None => println!("one package continues where the other ends"),
                }
                return Ok(false);
            }
            println!("the packages are equal");
        }
    }
    Ok(true)
}
