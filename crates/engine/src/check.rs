//! Proves that a function's checks cannot fail, for all inputs.

use stemma_core::ast::*;
use stemma_solver::z3::ast::Bool;
use stemma_solver::{Answer, Limits, Query};

use crate::encode::Term;
use crate::execute::{Execution, Unsupported, What};
use crate::interpret::{End, Interpreter, Site};
use crate::value::Value;

#[derive(Debug, Clone)]
pub struct Options {
    pub limits: Limits,
    /// Calls inside calls that are still inlined.
    pub depth: usize,
    /// Statements in a function after inlining.
    pub statements: usize,
    /// Also ask cvc5. If it disagrees with Z3, the answer is unknown.
    pub cross_check: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options { limits: Limits::default(), depth: 32, statements: 20_000, cross_check: false }
    }
}

/// The answer for a whole function. Only `Proved` is a pass.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    Refuted,
    /// A solver gave up, or the engine contradicted itself.
    Unknown,
    Unsupported,
}

#[derive(Debug, Clone)]
pub struct Report {
    pub instance: String,
    pub verdict: Verdict,
    pub findings: Vec<Finding>,
    pub unsupported: Option<Unsupported>,
    /// What was taken for granted, and where.
    pub assumptions: Vec<(AssumeReason, String, u32)>,
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub what: What,
    /// The program that holds the check. It can be an inlined callee.
    pub instance: String,
    pub source: u32,
    pub outcome: Outcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Proved,
    Refuted(Counterexample),
    Unknown(String),
}

/// Inputs that make a check fail. The interpreter has confirmed it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counterexample {
    pub inputs: Vec<(Variable, Value)>,
    /// The values given to `havoc`, where it sits, for what is not an input.
    pub choices: Vec<(Site, Value)>,
}

/// Unknown inputs for a program.
pub(crate) fn inputs(package: &Package, program: &Program) -> Result<Vec<Term>, Unsupported> {
    let term = |p: &Variable| {
        Term::fresh(&p.name, &p.ty, package).map_err(|reason| Unsupported {
            reason: format!("parameter {}: {reason}", p.source_name.as_ref().unwrap_or(&p.name)),
            instance: program.instance.clone(),
            source: None,
        })
    };
    program.params.iter().map(term).collect()
}

/// Checks one program. Nothing about the inputs is assumed.
pub fn check(package: &Package, program: &Program, options: &Options) -> Report {
    let mut report = Report {
        instance: program.instance.clone(),
        verdict: Verdict::Unsupported,
        findings: vec![],
        unsupported: None,
        assumptions: vec![],
    };
    // A gap anywhere in a function makes it unsupported, whether or not a path
    // leads there.
    let own = |g: &&Gap| g.instance.as_ref() == Some(&program.instance);
    if let Some(gap) = package.gaps.iter().find(own) {
        report.unsupported = Some(Unsupported {
            reason: format!("{}: {}", gap.reason, gap.explanation),
            instance: program.instance.clone(),
            source: None,
        });
        return report;
    }
    let mut execution = Execution::new(package, options);
    let run = inputs(package, program).and_then(|args| {
        let exits = execution.run(program, args.clone(), Bool::from_bool(true))?;
        Ok((args, exits))
    });
    let (args, exits) = match run {
        Ok(done) => done,
        Err(unsupported) => {
            report.unsupported = Some(unsupported);
            return report;
        }
    };
    report.assumptions = execution.assumptions.clone();

    for o in &execution.obligations {
        let query = Query::new(execution.facts[..o.facts].iter().chain([&o.fails]));
        let expected = |end: &End| matches!((end, &o.what), (End::Failed { check, .. }, What::Check(c)) if check == c);
        report.findings.push(Finding {
            what: o.what.clone(),
            instance: o.instance.clone(),
            source: o.source,
            outcome: ask(&query, package, program, &execution, &args, options, expected),
        });
    }
    // With no contract, no exception is allowed.
    for r in &exits.raised {
        let query = Query::new(execution.facts.iter().chain([&r.when]));
        let expected = |end: &End| matches!(end, End::Raised { kind, .. } if *kind == r.kind);
        report.findings.push(Finding {
            what: What::Raises(r.kind.clone()),
            instance: program.instance.clone(),
            source: r.source,
            outcome: ask(&query, package, program, &execution, &args, options, expected),
        });
    }

    let any = |test: fn(&Outcome) -> bool| report.findings.iter().any(|f| test(&f.outcome));
    report.verdict = if any(|o| matches!(o, Outcome::Refuted(_))) {
        Verdict::Refuted
    } else if any(|o| matches!(o, Outcome::Unknown(_))) {
        Verdict::Unknown
    } else {
        Verdict::Proved
    };
    if report.verdict == Verdict::Proved && !report.assumptions.is_empty() {
        // Contradictory assumptions would prove anything.
        let ends = exits.returned.iter().map(|(when, _)| when);
        let ends: Vec<&Bool> = ends.chain(exits.raised.iter().map(|r| &r.when)).collect();
        let some_end = Bool::or(&ends);
        let query = Query::new(execution.facts.iter().chain([&some_end]));
        if !matches!(query.ask(options.limits), Answer::Satisfiable(_)) {
            report.verdict = Verdict::Unknown;
            report.unsupported = Some(Unsupported {
                reason: "the assumptions could not be shown to allow any run".into(),
                instance: program.instance.clone(),
                source: None,
            });
        }
    }
    report
}

/// Asks the solver whether a check can fail, and runs any counterexample.
fn ask(
    query: &Query,
    package: &Package,
    program: &Program,
    execution: &Execution,
    args: &[Term],
    options: &Options,
    expected: impl Fn(&End) -> bool,
) -> Outcome {
    let answer = query.ask(options.limits);
    if options.cross_check && !matches!(answer, Answer::Unknown(_)) {
        let satisfiable = matches!(answer, Answer::Satisfiable(_));
        match query.ask_cvc5(options.limits) {
            Ok(Some(other)) if other == satisfiable => {}
            Ok(Some(_)) => return Outcome::Unknown("internal error: Z3 and cvc5 disagree".into()),
            Ok(None) => return Outcome::Unknown("cvc5 gave no answer".into()),
            Err(error) => return Outcome::Unknown(error.to_string()),
        }
    }
    let model = match answer {
        Answer::Unsatisfiable => return Outcome::Proved,
        Answer::Unknown(reason) => return Outcome::Unknown(reason),
        Answer::Satisfiable(model) => model,
    };
    let values = args.iter().map(|a| a.value(&model)).collect::<Option<Vec<_>>>();
    let choices = execution.choices.iter().map(|(s, t)| Some((s.clone(), t.value(&model)?)));
    let (Some(values), Some(choices)) = (values, choices.collect::<Option<Vec<_>>>()) else {
        return Outcome::Unknown("the solver's counterexample could not be read".into());
    };
    let mut interpreter = Interpreter::new(package);
    interpreter.choices = choices.iter().cloned().collect();
    let end = interpreter.run(program, values.clone());
    if !expected(&end) {
        return Outcome::Unknown(format!(
            "internal error: the solver's counterexample ends with {end:?}"
        ));
    }
    let inputs = program.params.iter().cloned().zip(values).collect();
    Outcome::Refuted(Counterexample { inputs, choices })
}
