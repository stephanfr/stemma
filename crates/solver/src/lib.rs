//! Solver bindings. The engine sends its queries through this crate.

use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Duration;

pub use z3;
use z3::{Model, Params, SatResult, Solver, ast::Bool};

/// The version of the Z3 library that is actually loaded, such as `5.5.0.0`.
pub fn z3_version() -> &'static str {
    z3::full_version()
}

/// What one query may use. Reaching a limit gives [`Answer::Unknown`].
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    pub time: Duration,
    pub memory_megabytes: u32,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { time: Duration::from_secs(10), memory_megabytes: 2048 }
    }
}

pub enum Answer {
    /// No values make all assertions true.
    Unsatisfiable,
    Satisfiable(Model),
    /// Why there is no answer, such as `timeout`.
    Unknown(String),
}

/// A question for a solver: can all of these be true at once?
pub struct Query {
    solver: Solver,
}

impl Query {
    pub fn new<'a>(assertions: impl IntoIterator<Item = &'a Bool>) -> Self {
        let solver = Solver::new();
        assertions.into_iter().for_each(|a| solver.assert(a));
        Query { solver }
    }

    /// Adds something to all further questions.
    pub fn assert(&self, more: &Bool) {
        self.solver.assert(more);
    }

    /// Asks with one more assertion, which is forgotten afterwards. Many
    /// questions about the same things are faster this way.
    pub fn with<T>(&self, more: &Bool, ask: impl FnOnce(&Query) -> T) -> T {
        self.solver.push();
        self.solver.assert(more);
        let result = ask(self);
        self.solver.pop(1).expect("it was pushed");
        result
    }

    pub fn ask(&self, limits: Limits) -> Answer {
        let mut params = Params::new();
        let time = u32::try_from(limits.time.as_millis()).unwrap_or(u32::MAX - 1);
        params.set_u32("timeout", time);
        params.set_u32("max_memory", limits.memory_megabytes);
        if let Err(error) = self.solver.set_params(&params) {
            return Answer::Unknown(format!("the limits were not accepted: {error:?}"));
        }
        match self.solver.check() {
            SatResult::Unsat => Answer::Unsatisfiable,
            SatResult::Sat => match self.solver.get_model() {
                Some(model) => Answer::Satisfiable(model),
                None => Answer::Unknown("no model".into()),
            },
            SatResult::Unknown => {
                Answer::Unknown(self.solver.get_reason_unknown().unwrap_or_default())
            }
        }
    }

    /// Asks cvc5 the same question, as a separate program. `Some(true)` means
    /// satisfiable, and `None` that it gave no answer.
    pub fn ask_cvc5(&self, limits: Limits) -> std::io::Result<Option<bool>> {
        let mut child = Command::new("cvc5")
            .args(["--lang=smt2", "--quiet"])
            .arg(format!("--tlimit={}", limits.time.as_millis()))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let text = format!("(set-logic ALL)\n{}", self.solver.to_smt2());
        // Dropped after writing, which ends cvc5's input.
        child.stdin.take().expect("stdin is piped").write_all(text.as_bytes())?;
        let output = child.wait_with_output()?;
        let answer = String::from_utf8_lossy(&output.stdout);
        match answer.lines().next().map(str::trim) {
            Some("sat") => Ok(Some(true)),
            Some("unsat") => Ok(Some(false)),
            _ if output.stderr.is_empty() && answer.trim().is_empty() => Ok(None),
            Some("unknown") => Ok(None),
            _ => Err(std::io::Error::other(format!(
                "cvc5: {answer}{}",
                String::from_utf8_lossy(&output.stderr)
            ))),
        }
    }
}
