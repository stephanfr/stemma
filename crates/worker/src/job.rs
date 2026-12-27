//! One question to the engine, and its answer, as JSON.
//!
//! Answers are kept and reused for as long as the question is the same, while
//! the code around it changes. So they name places by their position in a
//! program, and parameters and cases by their number.

use serde_json::{Value as Json, json};
use stemma_core::ast::{Hash, Package, View};
use stemma_engine::contract::{Fault, Sample, examine, samples};
use stemma_engine::interpret::End;
use stemma_engine::value::Value;
use stemma_engine::{
    Contracts, Counterexample, Free, Options, Outcome, Report, Verdict, What, check, key, places,
    shown,
};
use stemma_spec::checked::Contract;
use stemma_spec::set::Set;
use stemma_spec::{Place, parse};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Question {
    /// Whether a program passes its checks and keeps its contract.
    Program { instance: String, view: View },
    /// Whether the contract for a function makes sense by itself.
    Contract { instance: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub question: Question,
    /// SHA-256 of the package.
    pub package: Hash,
    /// The definitions, contracts, rules of types and claims about loops it
    /// needs, each as text.
    pub specs: Vec<String>,
    pub cross_check: bool,
}

/// `status` is `proved`, `refuted`, `unknown` or `unsupported`.
#[derive(Debug, Clone, PartialEq)]
pub struct Answer {
    pub status: &'static str,
    pub detail: Json,
    pub solver: String,
}

pub fn options(cross_check: bool) -> Options {
    Options { cross_check, ..Options::default() }
}

pub fn view_name(view: View) -> &'static str {
    match view {
        View::Safety => "safety",
        View::Contract => "contract",
        View::Both => "both",
    }
}

pub fn view(name: &str) -> Option<View> {
    [View::Safety, View::Contract, View::Both].into_iter().find(|v| view_name(*v) == name)
}

impl Request {
    pub fn json(&self) -> Json {
        let (kind, instance, view) = match &self.question {
            Question::Program { instance, view } => ("program", instance, view_name(*view)),
            Question::Contract { instance } => ("contract", instance, ""),
        };
        let package: String = self.package.iter().map(|b| format!("{b:02x}")).collect();
        json!({
            "engine": key::engine(),
            "kind": kind,
            "instance": instance,
            "view": view,
            "package": package,
            "specs": self.specs,
            "cross_check": self.cross_check,
        })
    }

    pub fn parse(json: &Json) -> Option<Request> {
        let instance = json["instance"].as_str()?.to_string();
        let question = match json["kind"].as_str()? {
            "program" => Question::Program { instance, view: view(json["view"].as_str()?)? },
            "contract" => Question::Contract { instance },
            _ => return None,
        };
        let digits = json["package"].as_str().filter(|p| p.len() == 64 && p.is_ascii())?;
        let mut package = [0; 32];
        for (i, byte) in package.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).ok()?;
        }
        let specs = json["specs"].as_array()?.iter().map(|s| s.as_str().map(String::from));
        Some(Request {
            question,
            package,
            specs: specs.collect::<Option<_>>()?,
            cross_check: json["cross_check"].as_bool()?,
        })
    }
}

/// Answers a request. Fails if this is not the question that `key` stands for:
/// an answer to another one would be kept under the wrong key.
pub fn answer(request: &Request, wanted: Hash, package: &Package) -> Result<Answer, String> {
    let mut items = vec![];
    for text in &request.specs {
        let parsed = parse(text, Place { line: 1, column: 1 }).map_err(|e| e.to_string())?;
        items.extend(parsed.into_iter().map(|item| ((), item)));
    }
    let set = Set::new(&items, package).map_err(|((), e)| e.to_string())?;
    let contracts = Contracts::of(&set);
    let options = options(request.cross_check);
    let mismatch = || Err("the key does not belong to this question".to_string());
    let mut solver = format!("z3 {}", stemma_engine::z3_version());
    if request.cross_check {
        solver += " and cvc5";
    }
    match &request.question {
        Question::Program { instance, view } => {
            let program =
                package.programs.iter().find(|p| p.instance == *instance && p.view == *view);
            let program = program.ok_or("the package has no such program")?;
            if key::program(package, program, &contracts, &options).0 != wanted {
                return mismatch();
            }
            let report = check(package, program, &contracts, &options);
            let status = match report.verdict {
                Verdict::Proved => "proved",
                Verdict::Refuted => "refuted",
                Verdict::Unknown => "unknown",
                Verdict::Unsupported => "unsupported",
                // Nothing is asked about these.
                Verdict::Assumed => return Err("the contract is assumed".into()),
            };
            Ok(Answer { status, detail: program_detail(package, *view, &report), solver })
        }
        Question::Contract { instance } => {
            let contract = contracts.get(instance.as_str()).ok_or("the contract is missing")?;
            if key::contract(package, contract, &options) != wanted {
                return mismatch();
            }
            let problems = examine(package, contract, &options);
            let undecided = |f: &Fault| matches!(f, Fault::Undecided(_));
            let status = if problems.iter().any(|p| p.what.is_error() && !undecided(&p.what)) {
                "refuted"
            } else if problems.iter().any(|p| undecided(&p.what)) {
                "unknown"
            } else {
                "proved"
            };
            let shown: Vec<Json> = problems
                .iter()
                .map(|p| {
                    let (what, cases) = match &p.what {
                        Fault::NotExhaustive => ("not exhaustive", vec![]),
                        Fault::Overlap(a, b) => ("overlap", vec![*a, *b]),
                        Fault::Unreachable(i) => ("unreachable", vec![*i]),
                        Fault::Impossible => ("impossible", vec![]),
                        Fault::Trivial => ("trivial", vec![]),
                        Fault::Undecided(_) => ("undecided", vec![]),
                    };
                    let reason = match &p.what {
                        Fault::Undecided(reason) => Some(reason),
                        _ => None,
                    };
                    let example = p.example.as_ref();
                    let example = example.map(|e| inputs(package, contract, e));
                    json!({
                        "what": what,
                        "cases": cases,
                        "reason": reason,
                        "example": example,
                    })
                })
                .collect();
            let samples = match status {
                "proved" => {
                    let samples = samples(package, contract, &options);
                    samples.iter().map(|s| sample(package, contract, s)).collect()
                }
                _ => vec![],
            };
            let detail = json!({ "problems": shown, "samples": samples });
            Ok(Answer { status, detail, solver })
        }
    }
}

/// One for each parameter. The place for a result has nothing to show.
fn inputs(package: &Package, contract: &Contract, values: &[Value]) -> Vec<Option<String>> {
    let params = contract.params.iter().map(|p| (p.name.as_str(), p.refers.as_ref()));
    shown(package, &params.collect::<Vec<_>>(), values)
}

fn sample(package: &Package, contract: &Contract, s: &Sample) -> Json {
    let (kind, value) = match &s.result {
        Some(Ok(value)) => ("returns", Some(value.to_string())),
        Some(Err(kind)) => ("raises", Some(kind.clone())),
        None => ("open", None),
    };
    json!({ "case": s.case, "inputs": inputs(package, contract, &s.inputs), "outcome": kind, "value": value })
}

fn program_detail(package: &Package, view: View, report: &Report) -> Json {
    let place = |instance: &str, source: u32| {
        json!([instance, places::position(package, view, instance, source)])
    };
    let called = |ty: &str| {
        let known = package.types.iter().find(|d| d.name == ty);
        known.map_or(ty, |d| &d.source_name).to_string()
    };
    let mut findings = vec![];
    for f in &report.findings {
        let what = match &f.what {
            What::Check(id) => json!({ "check": id }),
            What::Raises(kind) => json!({ "raises": kind }),
            What::Requires { callee, condition } => {
                json!({ "requires": callee, "condition": condition })
            }
            What::Claim { id, claim, first } => {
                json!({ "loop": [f.instance, id], "claim": claim, "first": first })
            }
            What::Object { callee, param } => json!({ "object": callee, "param": param }),
            What::Rule { callee, rule } => json!({ "rule": callee, "number": rule }),
            What::Kept(i) => json!({ "kept": i }),
            What::Changes => json!({ "changes": true }),
            What::Case(i) => json!({ "case": i }),
            What::Step(ty) => json!({ "step": called(ty) }),
            What::Stays { ty, rule } => {
                json!({ "stays": ty, "called": called(ty), "number": rule })
            }
            What::Race(ty) => json!({ "race": called(ty) }),
            What::Held(ty) => json!({ "held": called(ty) }),
        };
        let mut finding = match &f.outcome {
            Outcome::Proved => continue,
            Outcome::Unknown(reason) => json!({ "reason": reason }),
            Outcome::Refuted(c) => counterexample(package, c),
        };
        finding["what"] = what;
        finding["at"] = place(&f.instance, f.source);
        findings.push(finding);
    }
    let mut assumptions: Vec<Json> = report
        .assumptions
        .iter()
        .map(|(reason, instance, source)| json!([format!("{reason:?}"), place(instance, *source)]))
        .collect();
    assumptions.dedup();
    json!({
        "checks": report.findings.len(),
        "findings": findings,
        "reason": report.unsupported.as_ref().map(|u| &u.reason),
        "at": report.unsupported.as_ref().and_then(|u| Some(place(&u.instance, u.source?))),
        "assumptions": assumptions,
        "relies_on": report.relies_on,
        "for_valid": report.for_valid,
    })
}

fn counterexample(package: &Package, c: &Counterexample) -> Json {
    let params = c
        .inputs
        .iter()
        .map(|(p, _)| (p.source_name.as_deref().unwrap_or(&p.name), p.refers.as_ref()));
    let values: Vec<Value> = c.inputs.iter().map(|(_, value)| value.clone()).collect();
    let inputs = shown(package, &params.collect::<Vec<_>>(), &values);
    let choices: Vec<(String, String)> = c
        .choices
        .iter()
        .map(|(free, value)| {
            let what = match free {
                Free::Havoc => "an arbitrary value".to_string(),
                Free::Result(callee) => format!("the result of {callee}"),
                Free::Raised(callee) => format!("what {callee} raises"),
                Free::Changed(callee) => format!("an object after {callee}"),
            };
            (what, value.to_string())
        })
        .collect();
    let end = match &c.end {
        End::Returned(value) => format!("returns {value}"),
        End::Raised { kind, payload } => format!("raises {kind} with {payload}"),
        // The finding says the rest.
        End::Failed { .. }
        | End::Unmet { .. }
        | End::Broken { .. }
        | End::NoObject { .. }
        | End::Ruleless { .. }
        | End::Misstep { .. }
        | End::Unkept { .. }
        | End::Race { .. } => "stops there".into(),
        End::Impossible => "cannot run".into(),
        End::Unsupported(what) => format!("cannot be run: {what}"),
    };
    json!({ "inputs": inputs, "choices": choices, "end": end })
}
