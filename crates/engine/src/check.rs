//! Proves that a function's checks cannot fail, for all inputs.

use stemma_core::ast::*;
use stemma_solver::z3::ast::Bool;
use stemma_solver::{Answer, Limits, Query};
use stemma_spec::checked::{self, Contract};

use crate::contract::{self, Contracts, compute, holds, required};
use crate::encode::{self, Term};
use crate::execute::{Execution, Exits, Free, Unsupported, What};
use crate::interpret::{End, Interpreter};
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
    /// Nothing was proved: its contract is taken on trust.
    Assumed,
}

#[derive(Debug, Clone)]
pub struct Report {
    pub instance: String,
    pub verdict: Verdict,
    pub findings: Vec<Finding>,
    pub unsupported: Option<Unsupported>,
    /// What was taken for granted, and where.
    pub assumptions: Vec<(AssumeReason, String, u32)>,
    /// The functions whose contracts were used. The result only counts if those
    /// are proved too, or if one is willing to assume them.
    pub relies_on: Vec<String>,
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
    /// The values that this run needs and nothing determines.
    pub choices: Vec<(Free, Value)>,
    /// How the function then ends.
    pub end: End,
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

/// Checks one program, and that it keeps its contract if there is one. Nothing
/// about the inputs is assumed but what the contract requires.
pub fn check<'a>(
    package: &'a Package,
    program: &'a Program,
    contracts: &'a Contracts<'a>,
    options: &'a Options,
) -> Report {
    let mut report = Report {
        instance: program.instance.clone(),
        verdict: Verdict::Unsupported,
        findings: vec![],
        unsupported: None,
        assumptions: vec![],
        relies_on: vec![],
    };
    let contract = contracts.get(program.instance.as_str()).copied();
    if contract.is_some_and(|c| c.assumed.is_some()) {
        report.verdict = Verdict::Assumed;
        return report;
    }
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
    let mut execution = Execution::new(package, contracts, options);
    let run = inputs(package, program).and_then(|args| {
        let requires = contract.iter().flat_map(|c| &c.requires);
        execution.facts.extend(requires.map(|(_, t)| contract::truth(t, &args)));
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
    report.relies_on = execution.relies_on.iter().cloned().collect();
    let context = Context { package, program, contracts, execution: &execution, options };

    for o in &execution.obligations {
        let query = Query::new(execution.facts[..o.facts].iter().chain([&o.fails]));
        let expected = |_: &[Value], end: &End| match (end, &o.what) {
            (End::Failed { check, .. }, What::Check(wanted)) => check == wanted,
            (End::Unmet { callee: c, condition: n, .. }, What::Requires { callee, condition }) => {
                (c, n) == (callee, condition)
            }
            _ => false,
        };
        report.findings.push(Finding {
            what: o.what.clone(),
            instance: o.instance.clone(),
            source: o.source,
            outcome: context.ask(&query, &args, expected),
        });
    }
    // No exception is allowed that no contract mentions.
    for r in &exits.raised {
        let raising =
            |case: &&checked::Case| case.outcome == checked::Outcome::Raises(r.kind.clone());
        let allowing = || contract.iter().flat_map(|c| &c.cases).filter(raising);
        let not_allowed: Vec<Bool> =
            allowing().map(|case| contract::truth(&case.when, &args).not()).collect();
        let query = Query::new(execution.facts.iter().chain([&r.when]).chain(&not_allowed));
        let expected = |inputs: &[Value], end: &End| {
            matches!(end, End::Raised { kind, .. } if *kind == r.kind)
                && !allowing().any(|case| holds(&case.when, inputs))
        };
        report.findings.push(Finding {
            what: What::Raises(r.kind.clone()),
            instance: program.instance.clone(),
            source: r.source,
            outcome: context.ask(&query, &args, expected),
        });
    }
    // A separate program for contracts is the one to prove them of.
    let separate = |p: &Program| p.instance == program.instance && p.view == View::Contract;
    if let Some(contract) = contract
        && !(program.view == View::Safety && package.programs.iter().any(separate))
    {
        report.findings.extend(context.cases(contract, &args, &exits));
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
        let ends = ends.chain(exits.raised.iter().map(|r| &r.when)).cloned();
        let ends: Vec<Bool> = ends.collect();
        let some_end = encode::any(&ends);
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

struct Context<'a, 'b> {
    package: &'a Package,
    program: &'a Program,
    contracts: &'a Contracts<'a>,
    execution: &'b Execution<'a>,
    options: &'a Options,
}

impl Context<'_, '_> {
    /// Whether the function returns what each case of its contract says.
    /// Exceptions are looked at elsewhere.
    fn cases(&self, contract: &Contract, args: &[Term], exits: &Exits) -> Vec<Finding> {
        let mut findings = vec![];
        for (i, case) in contract.cases.iter().enumerate() {
            let wrong = match (&case.outcome, &exits.returned) {
                (checked::Outcome::Unspecified, _) => continue,
                // It never returns, so it never returns something wrong.
                (_, None) => Bool::from_bool(false),
                (checked::Outcome::Raises(_), Some((when, _))) => when.clone(),
                (checked::Outcome::Returns(v), Some((when, result))) => {
                    let right = result.equals(&contract::value(v, args));
                    Bool::and(&[when, &right.not()])
                }
            };
            let applies = contract::truth(&case.when, args);
            let query = Query::new(self.execution.facts.iter().chain([&applies, &wrong]));
            let expected = |inputs: &[Value], end: &End| {
                let End::Returned(result) = end else { return false };
                let right = match &case.outcome {
                    checked::Outcome::Returns(v) => compute(v, inputs) == *result,
                    _ => false,
                };
                holds(&case.when, inputs) && !right
            };
            findings.push(Finding {
                what: What::Case(i),
                instance: self.program.instance.clone(),
                source: self.program.blocks[0].ending.source,
                outcome: self.ask(&query, args, expected),
            });
        }
        findings
    }

    /// Asks the solver whether a check can fail, and runs any counterexample.
    fn ask(
        &self,
        query: &Query,
        args: &[Term],
        expected: impl Fn(&[Value], &End) -> bool,
    ) -> Outcome {
        let limits = self.options.limits;
        let answer = query.ask(limits);
        if self.options.cross_check && !matches!(answer, Answer::Unknown(_)) {
            let satisfiable = matches!(answer, Answer::Satisfiable(_));
            match query.ask_cvc5(limits) {
                Ok(Some(other)) if other == satisfiable => {}
                Ok(Some(_)) => {
                    return Outcome::Unknown("internal error: Z3 and cvc5 disagree".into());
                }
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
        let choices = self.execution.choices.iter();
        let choices = choices.map(|(site, free, t)| Some((site, free, t.value(&model)?)));
        let (Some(values), Some(choices)) = (values, choices.collect::<Option<Vec<_>>>()) else {
            return Outcome::Unknown("the solver's counterexample could not be read".into());
        };
        let mut interpreter = Interpreter::new(self.package);
        interpreter.choices =
            choices.iter().map(|(site, _, v)| ((*site).clone(), v.clone())).collect();
        interpreter.contracts = self.contracts.clone();
        let end = interpreter.run(self.program, values.clone());
        let own = self.contracts.get(self.program.instance.as_str());
        if !expected(&values, &end) || !own.is_none_or(|c| required(c, &values)) {
            return Outcome::Unknown(format!(
                "internal error: the solver's counterexample ends with {end:?}"
            ));
        }
        let inputs = self.program.params.iter().cloned().zip(values).collect();
        // Others belong to code that this run does not reach.
        let used = choices.into_iter().filter(|(site, _, _)| interpreter.chosen.contains(site));
        let choices = used.map(|(_, free, v)| (free.clone(), v)).collect();
        Outcome::Refuted(Counterexample { inputs, choices, end })
    }
}
