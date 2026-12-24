use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};
use stemma_core::ast::Package;

#[derive(Parser)]
#[command(name = "stemma", version, about = "Proves properties of unmodified source code")]
struct Args {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Work with Core packages (`.corepkg`) and their text form (`.core`)
    #[command(subcommand)]
    Package(PackageCommand),
}

#[derive(Subcommand)]
enum PackageCommand {
    /// Validate a package
    Check { file: PathBuf },
    /// Print a package in text form
    Print { file: PathBuf },
    /// Compare the contents of two packages, each in either form
    Compare { left: PathBuf, right: PathBuf },
}

fn main() -> ExitCode {
    match run(Args::parse().command) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("stemma: {error}");
            ExitCode::from(2)
        }
    }
}

fn run(command: Command) -> Result<ExitCode, Box<dyn Error>> {
    let Command::Package(command) = command;
    match command {
        PackageCommand::Check { file } => {
            read(&file)?;
            println!("{}: valid", file.display());
        }
        PackageCommand::Print { file } => print!("{}", stemma_core::print(&read(&file)?)),
        PackageCommand::Compare { left, right } => {
            let (a, b) = (read(&left)?, read(&right)?);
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
                return Ok(ExitCode::FAILURE);
            }
            println!("the packages are equal");
        }
    }
    Ok(ExitCode::SUCCESS)
}

/// Reads and validates a package. Text files end in `.core`.
fn read(path: &Path) -> Result<Package, Box<dyn Error>> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let package = match path.extension().is_some_and(|extension| extension == "core") {
        true => stemma_core::read_text(std::str::from_utf8(&bytes)?),
        false => stemma_core::read_binary(&bytes),
    };
    package.map_err(|e| format!("{}: {e}", path.display()).into())
}
