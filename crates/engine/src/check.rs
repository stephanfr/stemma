//! Proves that a function's checks cannot fail, for all inputs.

use std::collections::{HashMap, HashSet, VecDeque};

use stemma_core::ast::*;
use stemma_solver::z3::Model;
use stemma_solver::z3::ast::Bool;
use stemma_solver::{Answer, Limits, Query};
use stemma_spec::checked::{self, Contract};

use crate::contract::required;
use crate::contract::{Contracts, Given, Scope, contract_needs_whole, has_pointer, needs_whole};
use crate::encode::{self, Encoded, Term};
use crate::execute::{Execution, Exits, Free, Loops, Unsupported, What, programs_by_view};
use crate::interpret::{End, Interpreter};
use crate::memory::Memory;
use crate::symbols::Symbols;
use crate::value::Value;

/// How often loops are gone around to look for a mistake, once a proof has
/// failed.
const AROUND: usize = 4;

/// Statements in one run of the interpreter.
const STEPS: u64 = 1_000_000;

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
pub(crate) fn inputs(symbols: &Symbols, program: &Program) -> Result<Vec<Term>, Unsupported> {
    let term = |p: &Variable| {
        Term::fresh(&p.name, &p.ty, symbols).map_err(|reason| Unsupported {
            reason: format!("parameter {}: {reason}", p.source_name.as_ref().unwrap_or(&p.name)),
            instance: program.instance.clone(),
            source: None,
        })
    };
    program.params.iter().map(term).collect()
}

/// Whether a program, with what is inlined into it, uses pointers, or relies on
/// contracts and claims that need whole numbers.
pub(crate) fn whole(package: &Package, program: &Program, contracts: &Contracts) -> bool {
    let programs = programs_by_view(package);
    let safety = program.view != View::Contract;
    let mut seen: HashSet<&str> = HashSet::new();
    let mut waiting = vec![program];
    while let Some(p) = waiting.pop() {
        if !seen.insert(&p.instance) {
            continue;
        }
        let contract = contracts.get(p.instance.as_str());
        if contract.is_some_and(|c| contract_needs_whole(c)) {
            return true;
        }
        if seen.len() > 1 && contract.is_some() {
            continue;
        }
        let keeps = contracts.loops.values().filter(|l| l.instance == p.instance);
        if needs_whole(keeps.flat_map(|l| &l.keeps).map(|(_, t)| t))
            || p.params.iter().chain(&p.locals).any(|v| has_pointer(package, &v.ty))
        {
            return true;
        }
        for s in p.blocks.iter().flat_map(|b| &b.statements) {
            if let StatementKind::Call { callee: Callee::Direct(name), .. } = &s.kind {
                // One that was only declared can have a contract too.
                if contracts.get(name.as_str()).is_some_and(|c| contract_needs_whole(c)) {
                    return true;
                }
                waiting.extend(programs.get(&(name.as_str(), safety)));
            }
        }
    }
    false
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
    let cannot =
        |reason: String| Unsupported { reason, instance: program.instance.clone(), source: None };
    // A gap anywhere in a function makes it unsupported, whether or not a path
    // leads there.
    let own = |g: &&Gap| g.instance.as_ref() == Some(&program.instance);
    if let Some(gap) = package.gaps.iter().find(own) {
        report.unsupported = Some(cannot(format!("{}: {}", gap.reason, gap.explanation)));
        return report;
    }
    if contract.is_none() && program.params.iter().any(|p| has_pointer(package, &p.ty)) {
        let reason = "it is given a pointer, so it needs a contract that says what is there";
        report.unsupported = Some(cannot(reason.into()));
        return report;
    }
    let whole = whole(package, program, contracts);
    let task = Task { package, program, contract, contracts, options };
    let symbols = Symbols::new(package, whole);
    let attempt = match task.attempt(&symbols, Loops::Cut) {
        Ok(attempt) => attempt,
        Err(unsupported) => {
            report.unsupported = Some(unsupported);
            return report;
        }
    };
    report.assumptions = attempt.execution.assumptions.clone();
    report.relies_on = attempt.execution.relies_on.iter().cloned().collect();

    let loose = &attempt.execution.loose;
    let mut open = vec![];
    for question in &attempt.questions {
        let outcome = match attempt.ask(question, &[], options) {
            Answered::No => Outcome::Proved,
            // What a cut loop leaves open need not be possible.
            Answered::Yes(_) if !loose.is_empty() => {
                open.push(report.findings.len());
                Outcome::Unknown("what is claimed about its loops is not enough".into())
            }
            Answered::Yes(model) => task.example(&attempt, question, &model),
            Answered::Unknown(reason) => {
                open.push(report.findings.len());
                Outcome::Unknown(reason)
            }
        };
        report.findings.push(Finding {
            what: question.what.clone(),
            instance: question.instance.clone(),
            source: question.source,
            outcome,
        });
    }
    if !open.is_empty() && !loose.is_empty() {
        task.look_for_mistakes(whole, &mut report.findings, &open);
    }

    let any = |test: fn(&Outcome) -> bool| report.findings.iter().any(|f| test(&f.outcome));
    report.verdict = if any(|o| matches!(o, Outcome::Refuted(_))) {
        Verdict::Refuted
    } else if any(|o| matches!(o, Outcome::Unknown(_))) {
        Verdict::Unknown
    } else {
        Verdict::Proved
    };
    if report.verdict == Verdict::Unknown
        && let Some(silent) = loose.iter().find(|l| !l.claimed)
    {
        // Not for the solver to find out.
        report.verdict = Verdict::Unsupported;
        report.findings.clear();
        report.unsupported = Some(Unsupported {
            reason: "a loop about which more has to be said, with `loop … keeps`".into(),
            instance: silent.instance.clone(),
            source: Some(silent.source),
        });
    }
    if report.verdict == Verdict::Proved && !report.assumptions.is_empty() {
        // Contradictory assumptions would prove anything.
        let ends = attempt.exits.returned.iter().map(|(when, ..)| when);
        let ends = ends.chain(attempt.exits.raised.iter().map(|r| &r.when)).cloned();
        let some_end = encode::any(&ends.collect::<Vec<_>>());
        let facts = symbols.facts();
        let query = Query::new(facts.iter().chain(&attempt.execution.facts).chain([&some_end]));
        if !matches!(query.ask(options.limits), Answer::Satisfiable(_)) {
            report.verdict = Verdict::Unknown;
            let reason = "the assumptions could not be shown to allow any run";
            report.unsupported = Some(cannot(reason.into()));
        }
    }
    report
}

/// Something to prove: these cannot all be true at once.
struct Question {
    what: What,
    instance: String,
    source: u32,
    /// How many of the execution's facts are known by then.
    facts: usize,
    more: Vec<Bool>,
}

enum Answered {
    /// It cannot happen.
    No,
    Yes(Model),
    Unknown(String),
}

/// One way of running a program on unknown values.
struct Attempt<'a> {
    execution: Execution<'a>,
    args: Vec<Term>,
    exits: Exits,
    questions: Vec<Question>,
}

impl Attempt<'_> {
    fn ask(&self, question: &Question, small: &[Bool], options: &Options) -> Answered {
        let facts = self.execution.symbols.facts();
        let own = &self.execution.facts[..question.facts];
        let query = Query::new(facts.iter().chain(own).chain(&question.more).chain(small));
        let answer = query.ask(options.limits);
        if options.cross_check && !matches!(answer, Answer::Unknown(_)) {
            let satisfiable = matches!(answer, Answer::Satisfiable(_));
            match query.ask_cvc5(options.limits) {
                Ok(Some(other)) if other == satisfiable => {}
                Ok(Some(_)) => {
                    return Answered::Unknown("internal error: Z3 and cvc5 disagree".into());
                }
                Ok(None) => return Answered::Unknown("cvc5 gave no answer".into()),
                Err(error) => return Answered::Unknown(error.to_string()),
            }
        }
        match answer {
            Answer::Unsatisfiable => Answered::No,
            Answer::Unknown(reason) => Answered::Unknown(reason),
            Answer::Satisfiable(model) => Answered::Yes(model),
        }
    }
}

struct Task<'a> {
    package: &'a Package,
    program: &'a Program,
    contract: Option<&'a Contract>,
    contracts: &'a Contracts<'a>,
    options: &'a Options,
}

impl<'a> Task<'a> {
    fn attempt<'b>(
        &self,
        symbols: &'b Symbols<'b>,
        loops: Loops,
    ) -> Result<Attempt<'b>, Unsupported>
    where
        'a: 'b,
    {
        let cannot =
            |reason| Unsupported { reason, instance: self.program.instance.clone(), source: None };
        let mut execution = Execution::new(symbols, self.contracts, self.options, loops);
        let args = inputs(symbols, self.program)?;
        let scope = Scope::new(symbols, &args);
        for (_, t) in self.contract.iter().flat_map(|c| &c.requires) {
            execution.facts.push(scope.truth(t).map_err(cannot)?);
        }
        let always = Bool::from_bool(true);
        let exits = execution.run(self.program, args.clone(), always, Memory::default())?;

        let obligations = execution.obligations.iter().map(|o| Question {
            what: o.what.clone(),
            instance: o.instance.clone(),
            source: o.source,
            facts: o.facts,
            more: vec![o.fails.clone()],
        });
        let mut questions: Vec<Question> = obligations.collect();
        // No exception is allowed that no contract mentions.
        for r in &exits.raised {
            let mut more = vec![r.when.clone()];
            for case in self.allowing(&r.kind) {
                more.push(scope.truth(&case.when).map_err(cannot)?.not());
            }
            questions.push(Question {
                what: What::Raises(r.kind.clone()),
                instance: self.program.instance.clone(),
                source: r.source,
                facts: execution.facts.len(),
                more,
            });
        }
        // A separate program for contracts is the one to prove them of.
        let instance = &self.program.instance;
        let separate = |p: &Program| p.instance == *instance && p.view == View::Contract;
        if let Some(contract) = self.contract
            && !(self.program.view == View::Safety && self.package.programs.iter().any(separate))
        {
            for (i, case) in contract.cases.iter().enumerate() {
                if case.outcome == checked::Outcome::Unspecified {
                    continue;
                }
                questions.push(Question {
                    what: What::Case(i),
                    instance: instance.clone(),
                    source: self.program.blocks[0].ending.source,
                    facts: execution.facts.len(),
                    more: wrong(case, symbols, &args, &exits).map_err(cannot)?,
                });
            }
        }
        Ok(Attempt { execution, args, exits, questions })
    }

    /// The cases of the contract that allow an exception.
    fn allowing(&self, kind: &str) -> impl Iterator<Item = &'a checked::Case> {
        let raised = checked::Outcome::Raises(kind.into());
        self.contract.into_iter().flat_map(|c| &c.cases).filter(move |c| c.outcome == raised)
    }

    /// Goes around the loops a few times, for real, with the questions that a
    /// proof left open.
    fn look_for_mistakes(&self, whole: bool, findings: &mut [Finding], open: &[usize]) {
        let mut symbols = Symbols::new(self.package, whole);
        symbols.unfold = AROUND as u32 + 2;
        let Ok(attempt) = self.attempt(&symbols, Loops::Unroll(AROUND)) else { return };
        let small = symbols.small();
        let small: Vec<&[Bool]> = match small.first() {
            Some(first) => vec![first],
            None => vec![&[]],
        };
        for &i in open {
            let finding = &mut findings[i];
            let alike = |q: &&Question| {
                let what = match (&q.what, &finding.what) {
                    // A claim that is never wrong at first may be so later.
                    (
                        What::Claim { id: a, claim: m, first: x },
                        What::Claim { id: b, claim: n, first: y },
                    ) => (a, m, x) == (b, n, y),
                    (a, b) => a == b,
                };
                what && q.instance == finding.instance && q.source == finding.source
            };
            let options = Options { cross_check: false, ..self.options.clone() };
            for question in attempt.questions.iter().filter(alike) {
                for small in &small {
                    if let Answered::Yes(model) = attempt.ask(question, small, &options)
                        && let Ok(found) = self.confirmed(&attempt, question, &model)
                    {
                        finding.outcome = Outcome::Refuted(found);
                        break;
                    }
                }
                if matches!(finding.outcome, Outcome::Refuted(_)) {
                    break;
                }
            }
        }
    }

    /// The counterexample in a model, or a better one.
    fn example(&self, attempt: &Attempt, question: &Question, model: &Model) -> Outcome {
        let options = Options { cross_check: false, ..self.options.clone() };
        for small in attempt.execution.symbols.small() {
            if let Answered::Yes(model) = attempt.ask(question, &small, &options)
                && let Ok(found) = self.confirmed(attempt, question, &model)
            {
                return Outcome::Refuted(found);
            }
        }
        match self.confirmed(attempt, question, model) {
            Ok(found) => Outcome::Refuted(found),
            Err(_) if attempt.execution.symbols.approximate.get() => {
                Outcome::Unknown("it depends on an operation on bits that is not modeled".into())
            }
            Err(reason) => Outcome::Unknown(reason),
        }
    }

    /// Runs a counterexample, to see that it is one.
    fn confirmed(
        &self,
        attempt: &Attempt,
        question: &Question,
        model: &Model,
    ) -> Result<Counterexample, String> {
        let unreadable = || "the solver's counterexample could not be read".to_string();
        let values = attempt.args.iter().map(|a| a.value(model)).collect::<Option<Vec<_>>>();
        let values = values.ok_or_else(unreadable)?;
        let mut choices = vec![];
        for choice in &attempt.execution.choices {
            // Others belong to code that this run does not reach.
            if model.eval(&choice.when, true).and_then(|b| b.as_bool()) == Some(true) {
                let value = choice.value.value(model).ok_or_else(unreadable)?;
                choices.push((&choice.site, &choice.free, value));
            }
        }
        let mut interpreter = Interpreter::new(self.package);
        interpreter.steps = STEPS;
        for (site, _, value) in &choices {
            let these: &mut VecDeque<_> = interpreter.choices.entry((*site).clone()).or_default();
            these.push_back(value.clone());
        }
        interpreter.contracts = self.contracts.clone();
        let end = interpreter.run(self.program, values.clone());
        let allowed = self.contract.is_none_or(|c| required(c, &values) == Ok(true));
        if !self.shows(&question.what, &values, &end) || !allowed {
            return Err(format!("internal error: the solver's counterexample ends with {end:?}"));
        }
        let inputs = self.program.params.iter().cloned().zip(values).collect();
        // Nor does it get past the mistake.
        let mut used: HashMap<_, usize> = interpreter.chosen;
        let choices = choices.into_iter().filter(|(site, _, _)| {
            let left = used.get_mut(*site).filter(|n| **n > 0);
            left.map(|n| *n -= 1).is_some()
        });
        let choices = choices.map(|(_, free, v)| (free.clone(), v)).collect();
        Ok(Counterexample { inputs, choices, end })
    }

    /// Whether a run ends in the way that a question is about.
    fn shows(&self, what: &What, inputs: &[Value], end: &End) -> bool {
        let given = Given::new(inputs);
        match (what, end) {
            (What::Check(wanted), End::Failed { check, .. }) => check == wanted,
            (What::Requires { callee, condition }, End::Unmet { callee: c, condition: n, .. }) => {
                (c, n) == (callee, condition)
            }
            (What::Claim { id, claim, .. }, End::Broken { id: i, claim: n, .. }) => {
                (i, n) == (id, claim)
            }
            (What::Raises(wanted), End::Raised { kind, .. }) => {
                kind == wanted
                    && self.allowing(kind).all(|case| given.holds(&case.when) == Ok(false))
            }
            (What::Case(i), End::Returned(result)) => {
                let case = &self.contract.expect("it has cases").cases[*i];
                let wrong = match &case.outcome {
                    checked::Outcome::Returns(v) => given.compute(v).map(|v| v != *result),
                    checked::Outcome::Such(t) => {
                        let mut given = Given::new(inputs);
                        given.result = Some(result);
                        given.holds(t).map(|met| !met)
                    }
                    checked::Outcome::Raises(_) => Ok(true),
                    checked::Outcome::Unspecified => Ok(false),
                };
                given.holds(&case.when) == Ok(true) && wrong == Ok(true)
            }
            _ => false,
        }
    }
}

/// When a case applies but the function returns something else. Exceptions are
/// looked at elsewhere.
fn wrong(
    case: &checked::Case,
    symbols: &Symbols,
    args: &[Term],
    exits: &Exits,
) -> Encoded<Vec<Bool>> {
    let mut scope = Scope::new(symbols, args);
    let applies = scope.truth(&case.when)?;
    let wrong = match (&case.outcome, &exits.returned) {
        // It never returns, so it never returns something wrong.
        (_, None) | (checked::Outcome::Unspecified, _) => Bool::from_bool(false),
        (checked::Outcome::Raises(_), Some((when, ..))) => when.clone(),
        (checked::Outcome::Returns(v), Some((when, result, _))) => {
            Bool::and(&[when, &result.equals(&scope.value(v)?).not()])
        }
        (checked::Outcome::Such(t), Some((when, result, _))) => {
            scope.result = Some(result);
            Bool::and(&[when, &scope.truth(t)?.not()])
        }
    };
    Ok(vec![applies, wrong])
}
