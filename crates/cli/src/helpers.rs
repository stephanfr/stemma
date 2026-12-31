//! Copies of this program that answer questions about one package. The solver
//! makes the threads of one process wait for each other, so that proofs with
//! large numbers take twice as long there as in processes of their own.
//!
//! A helper only passes on what is short and settled: that something is proved,
//! or that a contract has nothing wrong. It says nothing about the rest, and
//! whoever asked has to find out alone.

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Mutex;
use std::time::Duration;

use serde_json::{Value as Json, json};
use stemma_core::ast::{AssumeReason, Package};
use stemma_engine::contract::{Fault, Problem, examine};
use stemma_engine::{Contracts, Options, Report, Verdict, check};
use stemma_spec::Place;
use stemma_spec::checked::Contract;

use crate::specs::Specs;
use crate::times::Times;

/// Of a helper's command line.
pub const FLAG: &str = "--answer";

pub struct Helpers {
    /// What each of them is started with.
    args: Vec<std::ffi::OsString>,
    idle: Mutex<Vec<Helper>>,
}

struct Helper {
    process: Child,
    /// `None` once it is told to stop.
    questions: Option<ChildStdin>,
    answers: BufReader<ChildStdout>,
}

impl Helpers {
    pub fn new(args: Vec<std::ffi::OsString>) -> Helpers {
        Helpers { args, idle: Mutex::default() }
    }

    /// `None` if the helper does not know, or if something is wrong with it.
    fn ask(&self, question: &Json) -> Option<Json> {
        let idle = self.idle.lock().expect("nobody panics with it").pop();
        let mut helper = match idle {
            Some(helper) => helper,
            None => Helper::start(&self.args).ok()?,
        };
        let answer = helper.ask(question)?;
        self.idle.lock().expect("nobody panics with it").push(helper);
        Some(answer).filter(|a| !a.is_null())
    }

    pub fn check(&self, instance: &str) -> Option<(Report, Times)> {
        let answer = self.ask(&json!({ "check": instance }))?;
        let assumptions = answer["assumptions"].as_array()?.iter().map(|one| {
            let reason = match one[0].as_str()? {
                "type-range" => AssumeReason::TypeRange,
                "abi" => AssumeReason::Abi,
                "allocation" => AssumeReason::Allocation,
                _ => return None,
            };
            Some((reason, one[1].as_str()?.to_string(), one[2].as_u64()?.try_into().ok()?))
        });
        let relies_on = answer["relies_on"].as_array()?.iter().map(|i| Some(i.as_str()?.into()));
        let times = Times::from_json(&answer["times"])?;
        let report = Report {
            instance: instance.into(),
            verdict: if answer["proved"].as_bool()? { Verdict::Proved } else { Verdict::Assumed },
            findings: vec![],
            unsupported: None,
            assumptions: assumptions.collect::<Option<_>>()?,
            relies_on: relies_on.collect::<Option<_>>()?,
            for_valid: answer["for_valid"].as_bool()?,
            unasked: 0,
            time: Duration::ZERO,
            prepared: Duration::ZERO,
        };
        Some((report, times))
    }

    /// The remarks about a contract that is not wrong.
    pub fn examine(&self, instance: &str) -> Option<Vec<Problem>> {
        let answer = self.ask(&json!({ "examine": instance }))?;
        let remark = |one: &Json| {
            let number = |i: usize| u32::try_from(one[i].as_u64()?).ok();
            let at = Place { line: number(0)?, column: number(1)? };
            let what = number(2).map_or(Fault::Trivial, |case| Fault::Unreachable(case as usize));
            Some(Problem { at, what, example: None })
        };
        answer.as_array()?.iter().map(remark).collect()
    }
}

impl Helper {
    fn start(args: &[std::ffi::OsString]) -> std::io::Result<Helper> {
        let mut process = Command::new(std::env::current_exe()?)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let questions = process.stdin.take();
        let answers = BufReader::new(process.stdout.take().expect("it is piped"));
        Ok(Helper { process, questions, answers })
    }

    fn ask(&mut self, question: &Json) -> Option<Json> {
        let input = self.questions.as_mut()?;
        writeln!(input, "{question}").and_then(|()| input.flush()).ok()?;
        let mut line = String::new();
        self.answers.read_line(&mut line).ok()?;
        serde_json::from_str(&line).ok()
    }
}

impl Drop for Helper {
    fn drop(&mut self) {
        // It ends when there is nothing more to read.
        self.questions = None;
        let _ = self.process.wait();
    }
}

/// What a helper does: a line with an answer for each line with a question.
pub fn answer(
    package: &Package,
    specs: &Specs,
    contracts: &Contracts,
    options: &Options,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    for line in std::io::stdin().lock().lines() {
        let question: Json = serde_json::from_str(&line?)?;
        let answer = if let Some(instance) = question["check"].as_str() {
            let program = package.programs.iter().find(|p| p.instance == instance);
            program.and_then(|p| {
                let report = check(package, p, contracts, options);
                settled(&report, &Times::of(package, specs, &report))
            })
        } else {
            let contract = question["examine"].as_str().and_then(|i| contracts.get(i));
            contract.and_then(|c| remarks(c, package, options))
        };
        println!("{}", answer.unwrap_or(Json::Null));
    }
    Ok(())
}

fn settled(report: &Report, times: &Times) -> Option<Json> {
    let proved = match report.verdict {
        Verdict::Proved => true,
        Verdict::Assumed => false,
        Verdict::Refuted | Verdict::Unknown | Verdict::Unsupported => return None,
    };
    let assumptions = report.assumptions.iter().map(|(reason, text, source)| {
        let reason = match reason {
            AssumeReason::TypeRange => "type-range",
            AssumeReason::Abi => "abi",
            AssumeReason::Allocation => "allocation",
        };
        json!([reason, text, source])
    });
    Some(json!({
        "proved": proved,
        "assumptions": assumptions.collect::<Vec<_>>(),
        "relies_on": report.relies_on,
        "for_valid": report.for_valid,
        "times": times.to_json(),
    }))
}

fn remarks(contract: &Contract, package: &Package, options: &Options) -> Option<Json> {
    let remark = |problem: &Problem| match problem {
        Problem { at, what: Fault::Trivial, example: None } => Some(json!([at.line, at.column])),
        Problem { at, what: Fault::Unreachable(case), example: None } => {
            Some(json!([at.line, at.column, case]))
        }
        _ => None,
    };
    examine(package, contract, options)
        .iter()
        .map(remark)
        .collect::<Option<Vec<_>>>()
        .map(Json::from)
}
