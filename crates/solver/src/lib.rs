//! Solver bindings. The engine sends its queries through this crate.

use std::io::Write;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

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
    /// When all questions have to be answered.
    pub until: Option<Instant>,
}

impl Limits {
    /// How long the next question may take, or `None` if there is no time left.
    pub fn left(&self) -> Option<Duration> {
        let Some(until) = self.until else { return Some(self.time) };
        let left = until.saturating_duration_since(Instant::now());
        // To a solver, 0 means no limit.
        (left >= Duration::from_millis(1)).then(|| left.min(self.time))
    }
}

impl Default for Limits {
    fn default() -> Self {
        Limits { time: Duration::from_secs(10), memory_megabytes: 2048, until: None }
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

    pub fn assertions(&self) -> Vec<Bool> {
        self.solver.get_assertions()
    }

    /// Asks with other random choices. For an example, they can be the difference
    /// between a second and forever.
    pub fn ask_otherwise(&self, seed: u32, limits: Limits) -> Answer {
        let mut params = Params::new();
        params.set_u32("random_seed", seed);
        self.ask_as(&params, limits)
    }

    /// Asks in Z3's general setup with its older solver for arithmetic, instead of
    /// what it picks by the look of the question. Each of the two is much better
    /// at some of the questions with many facts about whole numbers.
    pub fn ask_plainly(&self, seed: u32, limits: Limits) -> Answer {
        /// Z3's number for its solver based on the simplex method.
        const SIMPLEX: u32 = 2;
        let mut params = Params::new();
        params.set_bool("auto_config", false);
        params.set_u32("arith.solver", SIMPLEX);
        params.set_u32("random_seed", seed);
        self.ask_as(&params, limits)
    }

    fn ask_as(&self, params: &Params, limits: Limits) -> Answer {
        let other = Query::new(&self.assertions());
        match other.solver.set_params(params) {
            Ok(()) => other.ask(limits),
            Err(error) => Answer::Unknown(format!("the setup was not accepted: {error:?}")),
        }
    }

    pub fn ask(&self, limits: Limits) -> Answer {
        let Some(time) = limits.left() else { return Answer::Unknown("timeout".into()) };
        let mut params = Params::new();
        let time = u32::try_from(time.as_millis()).unwrap_or(u32::MAX - 1);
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
        let Some(time) = limits.left() else { return Ok(None) };
        let mut child = Command::new("cvc5")
            .args(["--lang=smt2", "--quiet"])
            .arg(format!("--tlimit={}", time.as_millis()))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        /// Longer than this, a question is written in another way.
        const LONG: usize = 4 << 20;
        let mut text = self.solver.to_smt2();
        if text.len() > LONG {
            // What is said more than once is only written once inside of a
            // single assertion. Many of them can be a hundred times as long.
            // It is not done for all, since each new term can change what Z3
            // tries first, and with it the examples that it finds.
            text = Query::new(&[Bool::and(&self.assertions())]).solver.to_smt2();
        }
        let text = format!("(set-logic ALL)\n{text}");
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
