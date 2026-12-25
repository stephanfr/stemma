//! `stemma-server`: runs the server, and manages accounts and workspaces for
//! whoever has the database.

use std::io::{BufRead, IsTerminal, Write};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use clap::{Parser, Subcommand};
use stemma_server::api::{App, router};
use stemma_server::auth::{hash_password, new_token};
use stemma_store::Store;

#[derive(Parser)]
#[command(name = "stemma-server", version, about = "Keeps specs, approvals and proofs")]
struct Args {
    /// The PostgreSQL database; by default what DATABASE_URL says
    #[arg(long, global = true)]
    database: Option<String>,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Answer requests until stopped
    Serve {
        /// Only an address of this machine, since connections are not encrypted
        #[arg(long, default_value = "127.0.0.1:7300")]
        listen: SocketAddr,
        /// The file with the secret for the workers. Written if it is not there
        #[arg(long)]
        worker_token_file: PathBuf,
        /// Ask cvc5 about everything too
        #[arg(long)]
        cross_check: bool,
        /// How long a worker may be silent before it loses its job, in seconds
        #[arg(long, default_value_t = 60, value_parser = clap::value_parser!(i32).range(1..=3600))]
        lease: i32,
    },
    /// Create an account. The password is read from standard input
    AddUser {
        email: String,
        #[arg(long)]
        name: String,
    },
    /// Give an account a new password and end its sessions
    SetPassword { email: String },
    /// Keep someone out, without touching what they have done
    CloseAccount { email: String },
    /// Let them in again
    OpenAccount { email: String },
    /// Create a workspace and its first admin
    AddWorkspace {
        name: String,
        /// The email address of an account
        #[arg(long)]
        admin: String,
    },
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[tokio::main]
async fn main() -> ExitCode {
    match run(Args::parse()).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("stemma-server: {error}");
            ExitCode::FAILURE
        }
    }
}

async fn run(args: Args) -> Result<()> {
    let url = args.database.or_else(|| std::env::var("DATABASE_URL").ok());
    let url = url.ok_or("name the database with --database or DATABASE_URL")?;
    let store = Store::connect(&url).await?;
    store.migrate().await?;
    match args.command {
        Command::Serve { listen, worker_token_file, cross_check, lease } => {
            if !listen.ip().is_loopback() {
                return Err("connections are not encrypted, so the server only listens on this \
                            machine; put a proxy with TLS or a tunnel in front of it"
                    .into());
            }
            let secret = worker_secret(&worker_token_file)?;
            let app = App::new(store, &secret, cross_check, lease);
            let listener = tokio::net::TcpListener::bind(listen).await?;
            println!("listening on http://{}", listener.local_addr()?);
            axum::serve(listener, router(Arc::new(app))).await?;
        }
        Command::AddUser { email, name } => {
            store.add_user(&email, &name, &hash_password(&read_password()?)?).await?;
        }
        Command::SetPassword { email } => {
            store.set_password(&email, &hash_password(&read_password()?)?).await?;
        }
        Command::CloseAccount { email } => store.set_active(&email, false).await?,
        Command::OpenAccount { email } => store.set_active(&email, true).await?,
        Command::AddWorkspace { name, admin } => store.add_workspace(&name, &admin).await?,
    }
    Ok(())
}

fn worker_secret(file: &Path) -> Result<String> {
    let at = |e: std::io::Error| format!("{}: {e}", file.display());
    if !file.exists() {
        use std::os::unix::fs::OpenOptionsExt;
        let mut options = std::fs::OpenOptions::new();
        let mut new = options.write(true).create_new(true).mode(0o600).open(file).map_err(at)?;
        writeln!(new, "{}", new_token())?;
    }
    let secret = std::fs::read_to_string(file).map_err(at)?.trim().to_string();
    if secret.len() < 32 {
        return Err(format!("{}: the secret needs at least 32 characters", file.display()).into());
    }
    Ok(secret)
}

fn read_password() -> Result<String> {
    let terminal = std::io::stdin().is_terminal();
    if terminal {
        eprint!("Password: ");
        echo(false);
    }
    let mut line = String::new();
    let read = std::io::stdin().lock().read_line(&mut line);
    if terminal {
        echo(true);
        eprintln!();
    }
    read?;
    Ok(line.trim_end_matches(['\r', '\n']).into())
}

/// If this fails, the password shows while it is typed, and nothing else.
fn echo(on: bool) {
    let _ = std::process::Command::new("stty").arg(if on { "echo" } else { "-echo" }).status();
}
