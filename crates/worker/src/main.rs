//! `stemma-worker`: takes proof jobs from the server and answers them.
//!
//! Each job runs in a process of its own. If a solver crashes or uses up its
//! memory, that costs one attempt at one job. If the whole worker disappears,
//! the server gives its jobs to another one when their time is up.

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

use clap::Parser;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use stemma_core::ast::Hash;
use stemma_engine::key;
use stemma_worker::client::{Client, Error};
use stemma_worker::job::{self, Request};
use uuid::Uuid;

#[derive(Parser)]
#[command(name = "stemma-worker", version, about = "Works on the proofs that a server has queued")]
struct Args {
    /// The address of the server
    #[arg(long, default_value = "http://localhost:7300")]
    server: String,
    /// The file with the secret that the server knows its workers by
    #[arg(long, required_unless_present = "answer")]
    token_file: Option<PathBuf>,
    /// How many jobs to work on at once; by default one for each processor
    #[arg(long)]
    jobs: Option<usize>,
    /// Stop when there is nothing left to do
    #[arg(long)]
    once: bool,
    /// Answer the one question on standard input. A worker starts itself this way
    #[arg(long, hide = true, value_name = "PACKAGE")]
    answer: Option<PathBuf>,
}

/// One job may take this long, however many queries it has.
const LONGEST: Duration = Duration::from_secs(1800);

type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

fn main() -> ExitCode {
    let args = Args::parse();
    let result = match &args.answer {
        Some(package) => std::thread::scope(|scope| {
            let thread = std::thread::Builder::new().stack_size(stemma_engine::STACK);
            let thread = thread.spawn_scoped(scope, || answer(package).map_err(|e| e.to_string()));
            thread?.join().expect("answering does not panic").map_err(Into::into)
        }),
        None => work(&args),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("stemma-worker: {error}");
            ExitCode::FAILURE
        }
    }
}

fn hash(text: &Json) -> Option<Hash> {
    let text = text.as_str().filter(|t| t.len() == 64 && t.is_ascii())?;
    let mut hash = [0; 32];
    for (i, byte) in hash.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(hash)
}

/// The inner process: one question, one answer.
fn answer(package: &Path) -> Result<()> {
    let mut text = String::new();
    std::io::stdin().read_line(&mut text)?;
    // The input stays open as long as the worker lives. Once it is gone, however
    // it went, nobody waits for the answer.
    std::thread::spawn(|| {
        let _ = std::io::copy(&mut std::io::stdin(), &mut std::io::sink());
        std::process::exit(1);
    });
    let claim: Json = serde_json::from_str(&text)?;
    let request = Request::parse(&claim["request"]).ok_or("the request cannot be read")?;
    let key = hash(&claim["key"]).ok_or("the key cannot be read")?;
    let bytes = std::fs::read(package)?;
    if Hash::from(Sha256::digest(&bytes)) != request.package {
        return Err("this is not the package that was asked about".into());
    }
    let package = stemma_core::read_binary(&bytes)?;
    let answer = job::answer(&request, key, &package)?;
    println!(
        "{}",
        json!({ "status": answer.status, "detail": answer.detail, "solver": answer.solver })
    );
    Ok(())
}

fn work(args: &Args) -> Result<()> {
    let file = args.token_file.as_ref().expect("required by clap");
    let token = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let scratch = std::env::temp_dir().join(format!("stemma-worker-{}", Uuid::new_v4()));
    std::fs::create_dir(&scratch)?;
    let processors = std::thread::available_parallelism().map_or(1, |n| n.get());
    let slots = args.jobs.unwrap_or(processors).max(1);
    let result = std::thread::scope(|scope| {
        let slots: Vec<_> = (0..slots)
            .map(|_| scope.spawn(|| Slot::new(args, token.trim(), &scratch)?.run(args.once)))
            .collect();
        slots.into_iter().try_for_each(|s| s.join().expect("a slot panicked"))
    });
    std::fs::remove_dir_all(&scratch)?;
    result
}

/// Works on one job at a time, under a name of its own.
struct Slot<'a> {
    name: String,
    client: Client,
    scratch: &'a Path,
}

impl<'a> Slot<'a> {
    fn new(args: &Args, token: &str, scratch: &'a Path) -> Result<Slot<'a>> {
        let client = Client::new(&args.server, Some(token.into()))?;
        Ok(Slot { name: Uuid::new_v4().to_string(), client, scratch })
    }

    fn run(&self, once: bool) -> Result<()> {
        let mut pause = Duration::from_millis(100);
        loop {
            let body = json!({ "worker": self.name, "engine": key::engine() });
            match self.client.post_json("/worker/claim", &body) {
                Ok(claim) if claim.is_object() => {
                    pause = Duration::from_millis(100);
                    if let Err(error) = self.job(&claim) {
                        eprintln!("stemma-worker: job {}: {error}", claim["key"]);
                    }
                    continue;
                }
                Ok(_) if once => return Ok(()),
                Ok(_) => {}
                // A wrong token does not become right by waiting.
                Err(error @ Error::Refused(400..500, _)) => return Err(error.into()),
                Err(error) if once => return Err(error.into()),
                Err(error) => eprintln!("stemma-worker: {error}"),
            }
            std::thread::sleep(pause);
            pause = (pause * 2).min(Duration::from_secs(3));
        }
    }

    fn job(&self, claim: &Json) -> Result<()> {
        let started = Instant::now();
        let mut body = json!({ "worker": self.name, "key": claim["key"] });
        let answer = self.package(claim).and_then(|package| self.ask(claim, &package));
        match answer {
            Ok(Some(answer)) => {
                body["answer"] = answer;
                body["millis"] = (started.elapsed().as_millis() as u64).into();
                self.client.post("/worker/finish", body.to_string().as_bytes())?;
                Ok(())
            }
            // Someone else has it now.
            Ok(None) => Ok(()),
            Err(error) => {
                self.client.post("/worker/release", body.to_string().as_bytes())?;
                Err(error)
            }
        }
    }

    /// The file with the package, which many jobs share.
    fn package(&self, claim: &Json) -> Result<PathBuf> {
        let name = &claim["request"]["package"];
        let name = hash(name).and(name.as_str()).ok_or("the request names no package")?;
        let file = self.scratch.join(name);
        if !file.exists() {
            let bytes = self.client.get(&format!("/worker/packages/{name}"))?;
            // Whole or not at all, since other slots look for it too.
            let part = self.scratch.join(format!("{name}-{}", self.name));
            std::fs::write(&part, bytes)?;
            std::fs::rename(&part, &file)?;
        }
        Ok(file)
    }

    /// Runs the inner process, and tells the server meanwhile that the job is in
    /// good hands. `None` if the server has given it to another worker.
    fn ask(&self, claim: &Json, package: &Path) -> Result<Option<Json>> {
        let mut child = Command::new(std::env::current_exe()?)
            .arg("--answer")
            .arg(package)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let done = self.watch(&mut child, claim);
        if !matches!(done, Ok(Some(_))) {
            // It may have ended by itself.
            let _ = child.kill();
            child.wait()?;
        }
        done
    }

    fn watch(&self, child: &mut Child, claim: &Json) -> Result<Option<Json>> {
        // One line, and the pipe stays open: see `answer`.
        writeln!(child.stdin.as_mut().expect("piped"), "{claim}")?;
        let mut output = child.stdout.take().expect("piped");
        // Read all along, or a long answer would fill the pipe and block.
        let reader = std::thread::spawn(move || {
            let mut text = String::new();
            output.read_to_string(&mut text).map(|_| text)
        });
        let lease = Duration::from_secs(claim["seconds"].as_u64().unwrap_or(60));
        let (started, mut renewed) = (Instant::now(), Instant::now());
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if started.elapsed() > LONGEST {
                return Err("it took too long".into());
            }
            if renewed.elapsed() > lease / 3 {
                let body = json!({ "worker": self.name, "key": claim["key"] });
                match self.client.post_json("/worker/renew", &body) {
                    Ok(Json::Bool(false)) => return Ok(None),
                    // The server may be back before the lease ends.
                    Err(error) => eprintln!("stemma-worker: {error}"),
                    Ok(_) => renewed = Instant::now(),
                }
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        let text = reader.join().expect("the reader does not panic")?;
        if !status.success() {
            return Err(format!("the inner process ended with {status}").into());
        }
        Ok(Some(serde_json::from_str(&text)?))
    }
}
