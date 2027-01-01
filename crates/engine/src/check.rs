//! Proves that a function's checks cannot fail, for all inputs.

use std::cell::Cell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::{Duration, Instant};

use stemma_core::ast::*;
use stemma_solver::z3::Model;
use stemma_solver::z3::ast::{Bool, Int};
use stemma_solver::{Answer, Limits, Query};
use stemma_spec::checked::{self, Contract, Rule};

use crate::contract::{
    Arguments, Contracts, Given, Scope, arguments, contract_needs_whole, has_pointer, missing,
    needs_whole, required, valid_contents,
};
use crate::encode::{self, Encoded, Term};
use crate::execute::{
    Execution, Exits, Free, Loops, Obligation, Unsupported, What, programs_by_view,
};
use crate::interpret::{End, Interpreter, changed};
use crate::memory::{Memory, certain, never};
use crate::pieces::{is_never, pieces, ways};
use crate::pointer::Base;
use crate::recursive::ends;
use crate::relevant::MANY;
use crate::shared::{Who, counts, stays};
use crate::symbols::Symbols;
use crate::value::Value;

/// How often loops are gone around to look for a mistake, once a proof has
/// failed.
const AROUND: usize = 4;

/// Terms of a sum in an example, once a few were not enough.
const TERMS: u32 = 16;

/// How a reason begins that is a mistake in Stemma or a solver.
const INTERNAL: &str = "internal error";

/// How many questions about one function are worth such a search.
const SEARCHES: u32 = 3;

/// Questions that are asked together.
const GROUP: usize = 40;

/// Statements in one run of the interpreter.
const STEPS: u64 = 1_000_000;

#[derive(Debug, Clone)]
pub struct Options {
    pub limits: Limits,
    /// The time for all questions about a function without a contract. Whatever is
    /// open by then is not proved. Such a function is checked for any arguments,
    /// which few are written for, so more is seldom worth it.
    pub alone: Duration,
    /// Calls inside calls that are still inlined.
    pub depth: usize,
    /// Statements in a function after inlining.
    pub statements: usize,
    /// Also ask cvc5. If it disagrees with Z3, the answer is unknown.
    pub cross_check: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            limits: Limits::default(),
            alone: Duration::from_secs(10),
            depth: 32,
            statements: 20_000,
            cross_check: false,
        }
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
    /// It has no contract, and was checked for valid arguments only: references
    /// lead to objects, and types keep their rules.
    pub for_valid: bool,
    /// How many questions were left out on purpose.
    pub unasked: usize,
    /// How long all of it took.
    pub time: Duration,
    /// How much of that was before the first question: to follow the code, and
    /// to find out about its loops.
    pub prepared: Duration,
}

impl Finding {
    /// What was asked, in which function, and where.
    pub fn asked(&self) -> (&What, &str, u32) {
        (&self.what, &self.instance, self.source)
    }
}

impl Report {
    /// Whether all is well so far, so that the next task is worth a look. If only
    /// `some` questions were asked, the verdict does not say.
    fn goes_on(&self, some: bool) -> bool {
        let proved = |f: &Finding| matches!(f.outcome, Outcome::Proved);
        let only_unasked = self.verdict == Verdict::Unknown
            && some
            && self.unsupported.is_none()
            && self.findings.iter().all(proved);
        self.verdict == Verdict::Proved || only_unasked
    }
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub what: What,
    /// The program that holds the check. It can be an inlined callee.
    pub instance: String,
    pub source: u32,
    pub outcome: Outcome,
    pub time: Duration,
    /// How many times the solver gave up on the way.
    pub gave_up: u32,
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

impl Counterexample {
    /// The inputs for a person: each with its name. What a function is given to
    /// put its result in is left out.
    pub fn shown(&self, package: &Package) -> Vec<(&str, String)> {
        let params = self
            .inputs
            .iter()
            .map(|(p, _)| (p.source_name.as_deref().unwrap_or(&p.name), p.refers.as_ref()));
        let params: Vec<_> = params.collect();
        let values: Vec<_> = self.inputs.iter().map(|(_, v)| v.clone()).collect();
        let shown = crate::store::shown(package, &params, &values);
        params.iter().zip(shown).filter_map(|(p, value)| Some((p.0, value?))).collect()
    }
}

/// Unknown inputs for a program.
pub(crate) fn inputs(symbols: &Symbols, program: &Program) -> Result<Arguments, Unsupported> {
    let params = program.params.iter();
    let params = params
        .map(|p| (p.source_name.as_ref().unwrap_or(&p.name).as_str(), &p.ty, p.refers.as_ref()));
    arguments(symbols, params).map_err(|reason| Unsupported {
        reason,
        instance: program.instance.clone(),
        source: None,
    })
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
        let contract = match seen.len() {
            1 => contracts.about(&p.instance),
            _ => contracts.get(p.instance.as_str()).copied(),
        };
        if contract.is_some_and(contract_needs_whole) {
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
            if matches!(s.kind, StatementKind::Load { .. } | StatementKind::Atomic(_)) {
                return true; // of a constant
            }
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
/// about the inputs is assumed but what the contract requires. If several tasks
/// may call it, this has to hold for each of them.
pub fn check<'a>(
    package: &'a Package,
    program: &'a Program,
    contracts: &'a Contracts<'a>,
    options: &'a Options,
) -> Report {
    check_some(package, program, contracts, options, None)
}

/// Says of a question whether to ask it: by what it is about, the function that
/// it came up in, and where.
pub type Wanted<'a> = &'a dyn Fn(&What, &str, u32) -> bool;

/// The same, but maybe only with the wanted questions. The report counts the
/// others, and the verdict is then never `Proved`.
pub fn check_some<'a>(
    package: &'a Package,
    program: &'a Program,
    contracts: &'a Contracts<'a>,
    options: &'a Options,
    wanted: Option<Wanted>,
) -> Report {
    let (began, some) = (Instant::now(), wanted.is_some());
    let tasks = contracts.about(&program.instance).map_or(1, |c| c.by.len().max(1));
    let mut all = check_as(package, program, contracts, options, wanted);
    for acting in 1..tasks {
        if !all.goes_on(some) {
            break;
        }
        let one = check_as(package, program, &contracts.acted_by(acting), options, wanted);
        let goes_on = one.goes_on(some);
        let new = |a: &(AssumeReason, String, u32)| !all.assumptions.contains(a);
        let assumptions: Vec<_> = one.assumptions.into_iter().filter(new).collect();
        all.assumptions.extend(assumptions);
        all.relies_on.extend(one.relies_on);
        all.relies_on.sort_unstable();
        all.relies_on.dedup();
        if goes_on {
            all.findings.extend(one.findings);
        } else {
            all.findings = one.findings;
        }
        all.unasked += one.unasked;
        (all.verdict, all.unsupported) = (one.verdict, one.unsupported);
        all.prepared += one.prepared;
    }
    all.time = began.elapsed();
    all
}

/// The same for one of the tasks.
fn check_as<'a>(
    package: &'a Package,
    program: &'a Program,
    contracts: &'a Contracts<'a>,
    options: &'a Options,
    wanted: Option<Wanted>,
) -> Report {
    let mut report = Report {
        instance: program.instance.clone(),
        verdict: Verdict::Unsupported,
        findings: vec![],
        unsupported: None,
        assumptions: vec![],
        relies_on: vec![],
        for_valid: false,
        unasked: 0,
        time: Duration::ZERO,
        prepared: Duration::ZERO,
    };
    let contract = contracts.about(&program.instance);
    report.for_valid = contract.is_some() && !contracts.contains_key(&*program.instance);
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
        let reason = contracts.unclear.get(&*program.instance).copied().unwrap_or(reason);
        report.unsupported = Some(cannot(reason.into()));
        return report;
    }
    let mut options = options.clone();
    if !contracts.contains_key(&*program.instance) {
        let until = Instant::now() + options.alone;
        options.limits.until = Some(options.limits.until.map_or(until, |u| u.min(until)));
    }
    let options = &options;
    let whole = whole(package, program, contracts);
    let task = Task { package, program, contract, contracts, options };
    let symbols = Symbols::new(package, whole);
    let began = Instant::now();
    let attempt = task.attempt(&symbols, Loops::Cut);
    report.prepared = began.elapsed();
    let attempt = match attempt {
        Ok(attempt) => attempt,
        Err(unsupported) => {
            // With more time, there might have been an answer.
            if contract.is_some() && options.limits.left().is_none() {
                report.verdict = Verdict::Unknown;
            }
            report.unsupported = Some(unsupported);
            return report;
        }
    };
    let used = symbols.uses.borrow().definitions();
    if let Some(Err(why)) = used.iter().map(|d| ends(package, d, options)).find(Result::is_err) {
        // What such a definition says could be a contradiction.
        report.unsupported = Some(cannot(why));
        return report;
    }
    report.assumptions = attempt.execution.assumptions.clone();
    report.relies_on = attempt.execution.relies_on.iter().cloned().collect();

    let loose = &attempt.execution.loose;
    let mut open = vec![];
    let trivial = |q: &Question| q.more.iter().any(is_never);
    let mut settled: Vec<bool> = attempt.questions.iter().map(trivial).collect();
    let mut group = 0;
    let mut searches = SEARCHES;
    for (n, question) in attempt.questions.iter().enumerate() {
        if wanted.is_some_and(|w| !w(&question.what, &question.instance, question.source)) {
            report.unasked += 1;
            continue;
        }
        let late = options.limits.left().is_none();
        let began = Instant::now();
        attempt.gave_up.set(0);
        if wanted.is_none() && n == group && n < attempt.asserted && !late {
            group = attempt.settle(n, &mut settled, options);
        }
        let answered = match settled[n] {
            true => Answered::No,
            false if late => {
                report.findings.push(Finding {
                    what: question.what.clone(),
                    instance: question.instance.clone(),
                    source: question.source,
                    outcome: Outcome::Unknown("timeout, as for all that is after it".into()),
                    time: Duration::ZERO,
                    gave_up: 0,
                });
                break;
            }
            false => attempt.ask_parts(question, options),
        };
        let outcome = match answered {
            Answered::No => Outcome::Proved,
            // What a cut loop leaves open need not be possible.
            Answered::Yes(_) if !loose.is_empty() => {
                open.push(report.findings.len());
                Outcome::Unknown("what is claimed about its loops is not enough".into())
            }
            Answered::Yes(model) => {
                let found = task.example(&attempt, question, &model);
                let refuted = |f: &Finding| matches!(f.outcome, Outcome::Refuted(_));
                // Looking further takes long, and one example is enough to see
                // that something is wrong.
                if let Outcome::Unknown(_) = found
                    && searches > 0
                    && !report.findings.iter().any(refuted)
                {
                    searches -= 1;
                    let longer = task.longer_example(&attempt, question, whole);
                    longer.map_or(found, Outcome::Refuted)
                } else {
                    found
                }
            }
            Answered::Unknown(reason) => {
                open.push(report.findings.len());
                // What other tasks may do makes a question hard. Without them it
                // may be easy, and an example that was run is one in any case.
                let shared = symbols.shared.get() && loose.is_empty();
                let wrong = reason.starts_with(INTERNAL);
                let refuted = |f: &Finding| matches!(f.outcome, Outcome::Refuted(_));
                if shared && !wrong && searches > 0 && !report.findings.iter().any(refuted) {
                    searches -= 1;
                    let found = task.small_example(&attempt, question);
                    found.map_or(Outcome::Unknown(reason), Outcome::Refuted)
                } else {
                    Outcome::Unknown(reason)
                }
            }
        };
        report.findings.push(Finding {
            what: question.what.clone(),
            instance: question.instance.clone(),
            source: question.source,
            outcome,
            time: began.elapsed(),
            gave_up: attempt.gave_up.get(),
        });
    }
    if !open.is_empty() && !loose.is_empty() {
        task.look_for_mistakes(whole, &mut report.findings, &open);
    }

    let any = |test: fn(&Outcome) -> bool| report.findings.iter().any(|f| test(&f.outcome));
    report.verdict = if any(|o| matches!(o, Outcome::Refuted(_))) {
        Verdict::Refuted
    } else if wanted.is_some() || any(|o| matches!(o, Outcome::Unknown(_))) {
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
#[derive(Clone)]
struct Question {
    what: What,
    instance: String,
    source: u32,
    /// How many of the execution's facts are known by then.
    facts: usize,
    /// How many of those that are always true have to do with it.
    learned: usize,
    more: Vec<Bool>,
}

enum Answered {
    /// It cannot happen.
    No,
    Yes(Model),
    Unknown(String),
}

/// How long a short try takes at most.
const SHORT: Duration = Duration::from_secs(2);

/// How many cases a part of a question is taken apart into at most, and how many
/// a whole one, since most of what it is about is the same in all its parts.
const CASES: [usize; 2] = [16, 48];

/// With how many steps from a question to the facts it is asked first.
pub(crate) const NEAR: [usize; 2] = [1, 2];

/// One way of running a program on unknown values.
struct Attempt<'a> {
    execution: Execution<'a>,
    args: Vec<Term>,
    exits: Exits,
    questions: Vec<Question>,
    /// So many of the first ones are about a condition that is known after
    /// them.
    asserted: usize,
    /// How many times the solver gave up on the question at hand.
    gave_up: Cell<u32>,
}

impl Attempt<'_> {
    /// Which questions can be answered with no several at a time.
    ///
    /// A group only knows what its first question does. That is enough if
    /// nothing but the group's own conditions was learned on the way: the first
    /// one to fail would do so with all of those before it met. Anything else,
    /// such as what a contract promises, could rule out a run in which an
    /// earlier question fails.
    ///
    /// This looks at the group that begins with one question, and says where it
    /// ends.
    fn settle(&self, start: usize, settled: &mut [bool], options: &Options) -> usize {
        let first = &self.questions[start];
        let next = |n: &usize| {
            *n < self.asserted && self.questions[*n].facts == first.facts + (*n - start)
        };
        let end = (start..start + GROUP).take_while(next).last().map_or(start + 1, |n| n + 1);
        let open: Vec<usize> = (start..end).filter(|n| !settled[*n]).collect();
        // Rules are easier one by one.
        let rules = matches!(first.what, What::Stays { .. });
        if open.len() > 1 && !rules {
            let fails = open.iter().map(|n| encode::all(&self.questions[*n].more));
            let together = Question {
                what: first.what.clone(),
                instance: first.instance.clone(),
                source: first.source,
                facts: first.facts,
                learned: self.questions[end - 1].learned,
                more: vec![encode::any(&fails.collect::<Vec<_>>())],
            };
            // Each by itself can be much easier.
            let time = options.limits.time.min(Duration::from_millis(1000));
            let limits = Limits { time, ..options.limits };
            let options = &Options { limits, ..options.clone() };
            if let Answered::No = self.ask(&together, &[], options) {
                open.into_iter().for_each(|n| settled[n] = true);
            }
        }
        end
    }

    fn ask(&self, question: &Question, small: &[Bool], options: &Options) -> Answered {
        match self.is_easy(question, small, options) {
            true => Answered::No,
            false => self.ask_at_last(question, small, options),
        }
    }

    /// The same with all that is known, once less has turned out not to be enough.
    fn ask_at_last(&self, question: &Question, small: &[Bool], options: &Options) -> Answered {
        let facts = &self.execution.symbols.facts()[..question.learned];
        let own = &self.execution.facts[..question.facts];
        if let Some(fewer) = self.connected(question, small)
            && let Answered::No = self.ask_with(&fewer, own, question, small, options)
        {
            return Answered::No;
        }
        self.ask_with(facts, own, question, small, options)
    }

    /// The first model that somebody can use, when the question is about an
    /// example. One of what is known in part is tried first: it comes sooner, and
    /// whoever tries it runs it. Each turn makes other random choices.
    fn find<T>(
        &self,
        question: &Question,
        (turn, small): (u32, &[Bool]),
        options: &Options,
        run: impl Fn(&Model) -> Option<T>,
    ) -> Option<T> {
        if self.is_easy(question, small, options) {
            return None;
        }
        let facts = &self.execution.symbols.facts()[..question.learned];
        let own = &self.execution.facts[..question.facts];
        if let Some(fewer) = self.connected(question, small) {
            match self.ask_with(&fewer, own, question, small, options) {
                Answered::No => return None,
                Answered::Yes(model) => {
                    if let Some(found) = run(&model) {
                        return Some(found);
                    }
                }
                Answered::Unknown(_) => {}
            }
        }
        let query = self.query(facts, own, question, small);
        if !self.execution.tracked.is_empty() {
            return match self.answer(&query, options.limits) {
                Answer::Satisfiable(model) => run(&model),
                _ => None,
            };
        }
        // Two short tries are more likely to find one than a long one is.
        let limits = Limits { time: options.limits.time / 2, ..options.limits };
        for seed in [2 * turn, 2 * turn + 1] {
            match query.ask_otherwise(seed, limits) {
                Answer::Satisfiable(model) => return run(&model),
                Answer::Unsatisfiable => return None,
                Answer::Unknown(_) => {}
            }
        }
        None
    }

    /// What was learned that has to do with a question, if some of it has not.
    fn connected(&self, question: &Question, small: &[Bool]) -> Option<Vec<Bool>> {
        let symbols = &self.execution.symbols;
        let own = &self.execution.facts[..question.facts];
        let said = own.iter().chain(&question.more).chain(small);
        let facts = symbols.facts_for(question.learned, &question.more, true, false);
        let chosen = symbols.names.choose(&facts, said, usize::MAX);
        chosen.or_else(|| (facts.len() < question.learned).then_some(facts))
    }

    /// What is known without what makes most questions harder.
    fn easy_of(&self, own: &[Bool], facts: &[Bool]) -> Vec<Bool> {
        let symbols = self.execution.symbols;
        // What comes after a call only needs what its contract says about it.
        let over = self.execution.inside.iter().filter(|r| r.end <= own.len());
        let over: HashSet<usize> = over.cloned().flatten().collect();
        let outside = own.iter().enumerate().filter(|(i, _)| !over.contains(i)).map(|(_, f)| f);
        outside.chain(facts).filter(|f| !symbols.spells(f)).cloned().collect()
    }

    /// Whether this is proved with only a part of what is known. Whatever is left
    /// out can only keep something from being proved.
    fn is_easy(&self, question: &Question, small: &[Bool], options: &Options) -> bool {
        let symbols = &self.execution.symbols;
        let facts = &symbols.facts_for(question.learned, &question.more, true, false);
        let own = &self.execution.facts[..question.facts];
        let easy = self.easy_of(own, facts);
        let claims = symbols.names.truths(question.more.iter().chain(small));
        let said = question.more.iter().chain(small);
        if symbols.settled.get()
            && !symbols.are_doubted(&claims)
            && let Some(fewer) = symbols.names.plain(&easy, said)
            && self.follows(&fewer, question, small, options)
        {
            return true;
        }
        if self.is_same(question, small, options)
            || self.is_in_cases(question, small, options, &mut { CASES[0] })
        {
            return true;
        }
        let easy: Vec<Bool> = easy.into_iter().filter(|f| !symbols.is_beside(f, &claims)).collect();
        for steps in NEAR {
            let said = question.more.iter().chain(small);
            if let Some(fewer) = symbols.names.choose(&easy, said, steps)
                && self.follows(&fewer, question, small, options)
            {
                return true;
            }
        }
        // What the checks in the code asked for follows from the rest.
        let is_check = |o: &&Obligation| matches!(o.what, What::Check(_));
        let checks = self.execution.obligations.iter().filter(is_check);
        let checks: HashSet<&Bool> = checks.filter_map(|o| own.get(o.facts)).collect();
        let few: Vec<Bool> = easy.into_iter().filter(|f| !checks.contains(f)).collect();
        let said: Vec<&Bool> = question.more.iter().chain(small).collect();
        let few = symbols.without_idle(few, &said);
        let connected = symbols.names.choose(&few, said.into_iter(), usize::MAX).unwrap_or(few);
        connected.len() < own.len() + facts.len()
            && (self.follows(&connected, question, small, options)
                || self.is_at_same_place(&connected, question, small, options))
    }

    /// If a claim about a stream is wrong, some byte is. Most earlier claims are
    /// about the same byte, but may count its place in the stream in another way.
    /// Where the two are easily seen to be the same place, that claim cannot have
    /// covered the byte. With both of this known, the rest is much easier.
    fn is_at_same_place(
        &self,
        facts: &[Bool],
        question: &Question,
        small: &[Bool],
        options: &Options,
    ) -> bool {
        if self.execution.tracked.is_empty() {
            return false;
        }
        let symbols = self.execution.symbols;
        let claims = symbols.names.truths(question.more.iter().chain(small));
        let Some((wrong, others)) = symbols.same_byte(&claims, facts) else { return false };
        let with = |new: &[&Bool]| {
            let more = question.more.iter().chain(new.iter().copied()).cloned().collect();
            Question { more, ..question.clone() }
        };
        let mut learned = vec![];
        for other in others {
            if options.limits.left().is_none() {
                return false;
            }
            let same = other.index.eq(&wrong.index);
            // Neither is used unless it is proved.
            let covered = [other.fact.clone(), wrong.fact.clone()];
            if self.follows_soon(&covered, &with(&[&same, &other.when]), small, options, SHORT)
                && self.follows_soon(facts, &with(&[&same.not()]), small, options, SHORT / 2)
            {
                learned.extend([same, other.when.not()]);
            }
        }
        !learned.is_empty()
            && self.follows(facts, &with(&learned.iter().collect::<Vec<_>>()), small, options)
    }

    /// Often, all the bytes that something is said about are known to be the same
    /// ones as before. Then no fact about a single one of them matters. There are
    /// many of those, which hide what the others have to do with it.
    fn is_same(&self, question: &Question, small: &[Bool], options: &Options) -> bool {
        let Some((of_all, near)) = self.of_all(question, small, true) else { return false };
        near.is_some_and(|near| self.follows_soon(&near, question, small, options, SHORT))
            || self.follows_soon(&of_all, question, small, options, SHORT)
    }

    /// What is known that is not about a single place in memory, and what of it
    /// has to do with a question, if that is less. `None` if nothing is shared.
    /// When claims are the same is only part of it if they are to be `compared`:
    /// that helps at once or not at all, and slows down whatever takes longer.
    fn of_all(
        &self,
        question: &Question,
        small: &[Bool],
        compared: bool,
    ) -> Option<(Vec<Bool>, Option<Vec<Bool>>)> {
        if self.execution.tracked.is_empty() {
            return None;
        }
        let symbols = self.execution.symbols;
        let of_all = symbols.facts_for(question.learned, &question.more, false, compared);
        let of_all = self.easy_of(&self.execution.facts[..question.facts], &of_all);
        let said = question.more.iter().chain(small);
        let near = symbols.names.choose(&of_all, said, usize::MAX);
        Some((of_all, near))
    }

    /// Whether this follows at once from which claims are the same.
    fn is_compared(&self, question: &Question, small: &[Bool], options: &Options) -> bool {
        self.of_all(question, small, true).is_some_and(|(of_all, near)| {
            self.follows_soon(&near.unwrap_or(of_all), question, small, options, SHORT)
        })
    }

    fn follows_soon(
        &self,
        facts: &[Bool],
        question: &Question,
        small: &[Bool],
        options: &Options,
        time: Duration,
    ) -> bool {
        let limits = Limits { time: options.limits.time.min(time), ..options.limits };
        self.follows(facts, question, small, &Options { limits, ..options.clone() })
    }

    /// The same in each of two cases, each of them maybe in two cases again. Where
    /// branches have met, most values are one thing or another by the same
    /// condition, and each side is much easier alone. After many early returns
    /// one side is mostly done at once, so what counts is not how deep this goes
    /// but how many cases may still be tried: `left`.
    fn is_in_cases(
        &self,
        question: &Question,
        small: &[Bool],
        options: &Options,
        left: &mut usize,
    ) -> bool {
        if self.execution.tracked.is_empty() || options.limits.left().is_none() {
            return false;
        }
        let Some(condition) = self.execution.symbols.turn(&question.more) else {
            // There is nothing easier left to ask, so this one gets all its time.
            let time = options.limits.time;
            if self.is_compared(question, small, options) {
                return true;
            }
            return self.of_all(question, small, false).is_some_and(|(of_all, near)| {
                near.is_some_and(|near| self.follows_soon(&near, question, small, options, time))
                    || self.follows_soon(&of_all, question, small, options, time)
            });
        };
        [condition.clone(), condition.not()].into_iter().all(|case| {
            let Some(fewer) = left.checked_sub(1) else { return false };
            *left = fewer;
            let more = question.more.iter().cloned().chain([case]).collect();
            let question = &Question { more, ..question.clone() };
            // What is still too large takes long, and its parts do not.
            let soon = self.of_all(question, small, false).is_some_and(|(of_all, near)| {
                self.follows_soon(&near.unwrap_or(of_all), question, small, options, SHORT)
            });
            soon || self.is_compared(question, small, options)
                || self.is_in_cases(question, small, options, left)
        })
    }

    /// The same for a promise that may be long. If it is too hard as a whole, it
    /// is proved part by part.
    fn ask_parts(&self, question: &Question, options: &Options) -> Answered {
        // Each part of a rule is easier, since fewer facts are about it.
        let shared = !self.execution.tracked.is_empty();
        let many = question.facts + question.learned >= MANY;
        let first = match question.what {
            What::Stays { .. } => true,
            What::Requires { .. } | What::Rule { .. } | What::Object { .. } | What::Held(_) => {
                shared
            }
            // As a whole, these are only hard when a lot is known.
            What::Kept(_) => shared && many,
            _ => false,
        };
        if first {
            // Most of them are about what has not changed since they were known.
            if shared
                && (self.is_same(question, &[], options)
                    || self.is_in_cases(question, &[], options, &mut { CASES[1] }))
            {
                return Answered::No;
            }
            if let Some(answered) = self.ask_pieces(question, options) {
                return answered;
            }
        }
        let whole = self.ask(question, &[], options);
        let Answered::Unknown(_) = whole else { return whole };
        if !matches!(question.what, What::Case(_)) {
            return whole;
        }
        // Without parts there is nothing more to try, and it stays open.
        self.ask_pieces(question, options).unwrap_or(whole)
    }

    fn ask_pieces(&self, question: &Question, options: &Options) -> Option<Answered> {
        for more in pieces(&question.more)? {
            if options.limits.left().is_none() {
                return Some(Answered::Unknown("timeout".into()));
            }
            let part = Question { more, ..question.clone() };
            if self.is_easy(&part, &[], options) {
                continue;
            }
            // Each way to get there is easier than all of them together.
            if let Some(ways) = ways(&part.more) {
                let way = |more| Question { more, ..question.clone() };
                if ways.into_iter().all(|more| self.is_easy(&way(more), &[], options)) {
                    continue;
                }
            }
            match self.ask_at_last(&part, &[], options) {
                Answered::No => {}
                // What breaks a part breaks the whole.
                other => return Some(other),
            }
        }
        Some(Answered::No)
    }

    /// What Z3 says. Where several tasks use an object, the same question can
    /// take a second or forever, by chance, and be easy in another setup. So
    /// one gets a short try, a longer one with another solver for arithmetic, and
    /// one with other random choices.
    fn answer(&self, query: &Query, limits: Limits) -> Answer {
        let answer = self.answer_in_time(query, limits);
        if let Answer::Unknown(_) = answer {
            self.gave_up.set(self.gave_up.get() + 1);
        }
        answer
    }

    fn answer_in_time(&self, query: &Query, limits: Limits) -> Answer {
        if limits.time > 2 * SHORT && !self.execution.tracked.is_empty() {
            let short = Limits { time: SHORT / 2, ..limits };
            let answer = Query::new(&query.assertions()).ask(short);
            let Answer::Unknown(_) = answer else { return answer };
            // Two tries in different setups solve more than a long one.
            let limits = Limits { time: limits.time * 3 / 4, ..limits };
            let answer = query.ask_plainly(1, limits);
            let Answer::Unknown(_) = answer else { return answer };
            return query.ask_otherwise(2, limits);
        }
        query.ask(limits)
    }

    fn query(&self, facts: &[Bool], own: &[Bool], question: &Question, small: &[Bool]) -> Query {
        // That others do nothing is only for examples. It is one of the things
        // that they may do, so nothing is lost without it.
        let symbols = self.execution.symbols;
        let loud = (small.is_empty() && symbols.shared.get()).then(|| symbols.quiet.not());
        let all = facts.iter().chain(own).chain(&question.more).chain(small).chain(&loud);
        Query::new(all)
    }

    /// Whether these facts are enough. If they are not, nobody needs to know what
    /// else is possible, so only a proof is checked by the other solver.
    fn follows(
        &self,
        facts: &[Bool],
        question: &Question,
        small: &[Bool],
        options: &Options,
    ) -> bool {
        let query = self.query(facts, &[], question, small);
        matches!(self.answer(&query, options.limits), Answer::Unsatisfiable)
            && (!options.cross_check || matches!(query.ask_cvc5(options.limits), Ok(Some(false))))
    }

    fn ask_with(
        &self,
        facts: &[Bool],
        own: &[Bool],
        question: &Question,
        small: &[Bool],
        options: &Options,
    ) -> Answered {
        let query = self.query(facts, own, question, small);
        let answer = self.answer(&query, options.limits);
        if options.cross_check && !matches!(answer, Answer::Unknown(_)) {
            let satisfiable = matches!(answer, Answer::Satisfiable(_));
            match query.ask_cvc5(options.limits) {
                Ok(Some(other)) if other == satisfiable => {}
                Ok(Some(_)) => {
                    return Answered::Unknown(format!("{INTERNAL}: Z3 and cvc5 disagree"));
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
        let Arguments { terms: args, mut memory } = inputs(symbols, self.program)?;
        execution.made = memory.own.len();
        execution.track(self.contract, &args, &mut memory).map_err(cannot)?;
        let scope = Scope::new(symbols, &args).in_memory(&memory, &memory);
        let by = self.contract.and_then(|c| self.contracts.task(c));
        let counts = |c, r: &Rule| counts(self.package, self.contracts, c, r, by);
        let given = self.contract.iter().flat_map(|c| c.given.iter().map(move |r| (c, r)));
        let given = given.filter(|(c, r)| counts(c, r)).map(|(_, r)| &r.truth);
        let required = self.contract.iter().flat_map(|c| &c.requires).map(|(_, t)| t);
        for t in given.chain(required) {
            execution.facts.push(scope.truth(t).map_err(cannot)?);
        }
        symbols.separate(&execution.facts, self.options.limits, self.options.cross_check);
        symbols.limit(&execution.facts, self.options.limits, self.options.cross_check);
        let always = Bool::from_bool(true);
        execution.are_apart().map_err(cannot)?;
        let mut exits = execution.run(self.program, args.clone(), always, memory.clone())?;
        // What it promises has to be true whenever the caller goes on.
        for t in execution.tracked.clone().iter().filter(|t| t.task.is_some()) {
            if let Some((when, _, after)) = &mut exits.returned {
                execution.others(t, Who::Others, when, after).map_err(cannot)?;
            }
            for r in &mut exits.raised {
                execution.others(t, Who::Others, &r.when, &mut r.memory).map_err(cannot)?;
            }
        }

        let obligations = execution.obligations.iter().map(|o| Question {
            what: o.what.clone(),
            instance: o.instance.clone(),
            source: o.source,
            facts: o.facts,
            learned: o.learned,
            more: vec![o.fails.clone()],
        });
        let mut questions: Vec<Question> = obligations.collect();
        let asserted = questions.len();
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
                learned: symbols.learned(),
                more,
            });
        }
        // A separate program for contracts is the one to prove them of.
        let instance = &self.program.instance;
        let separate = |p: &Program| p.instance == *instance && p.view == View::Contract;
        if let Some(contract) = self.contract
            && !(self.program.view == View::Safety && self.package.programs.iter().any(separate))
        {
            let mut ask = |what, more| {
                questions.push(Question {
                    what,
                    instance: instance.clone(),
                    source: self.program.blocks[0].ending.source,
                    facts: execution.facts.len(),
                    learned: symbols.learned(),
                    more,
                });
            };
            for (i, case) in contract.cases.iter().enumerate() {
                if case.outcome == checked::Outcome::Unspecified {
                    continue;
                }
                ask(What::Case(i), wrong(case, &scope, &exits).map_err(cannot)?);
            }
            if let Some((when, result, after)) = &exits.returned {
                let mut scope = Scope::new(symbols, &args).in_memory(&memory, after);
                scope.result = Some(result);
                for (i, rule) in contract.kept.iter().enumerate() {
                    if !stays(self.package, self.contracts, contract, rule, by) {
                        continue;
                    }
                    let holds = scope.truth(&rule.truth).map_err(cannot)?;
                    ask(What::Kept(i), vec![when.clone(), holds.not()]);
                }
            }
            // Nobody relies on what a function without a contract changes.
            if self.contracts.contains_key(&**instance) {
                let ends = exits.returned.iter().map(|(when, _, after)| (when, after));
                let ends = ends.chain(exits.raised.iter().map(|r| (&r.when, &r.memory)));
                let mut bad = vec![];
                for (when, after) in ends {
                    let changes = self.wrongly_changed(contract, &scope, after, &execution);
                    for change in changes.map_err(cannot)? {
                        bad.push(Bool::and(&[when, &change]));
                    }
                }
                if !bad.is_empty() {
                    ask(What::Changes, vec![encode::any(&bad)]);
                }
                for t in &execution.tracked {
                    let ends = exits.returned.iter().map(|(when, _, after)| (when, after));
                    let ends = ends.chain(exits.raised.iter().map(|r| (&r.when, &r.memory)));
                    for (when, after) in ends {
                        if let Some(lost) = execution.loses(t, &memory, after).map_err(cannot)? {
                            ask(What::Held(t.common.ty.clone()), vec![when.clone(), lost]);
                        }
                    }
                }
            }
        }
        Ok(Attempt { execution, args, exits, questions, asserted, gave_up: Cell::new(0) })
    }

    /// Writes that the contract does not mention, and objects that are not valid
    /// any more, each with the condition for it.
    fn wrongly_changed(
        &self,
        contract: &Contract,
        scope: &Scope,
        after: &Memory,
        execution: &Execution,
    ) -> Encoded<Vec<Bool>> {
        let symbols = scope.symbols;
        let mut allowed = vec![];
        for (place, ty) in changed(contract) {
            let size = ty.size(self.package).ok_or("a change of something without a size")?;
            allowed.push((scope.value(&place)?, Int::from_u64(size)));
        }
        // The bytes in a ring belong to the object.
        for (t, _) in allowed
            .iter()
            .filter_map(|(place, size)| execution.within(place.pointer(), size.as_u64()?).ok())
            .flatten()
            .collect::<Vec<_>>()
        {
            allowed.extend(execution.ring_of(&t, scope.before)?);
        }
        let mut bad = vec![];
        let mut next = &after.log;
        while let Some(write) = next {
            next = &write.earlier;
            if write.whose.foreign {
                continue;
            }
            let end = &write.offset.value + write.size();
            let mut inside = vec![];
            for (place, size) in &allowed {
                for way in &place.pointer().ways {
                    let Base::Given(region) = &way.base else { continue };
                    let far =
                        way.offset.distance(&write.offset).and_then(|n| u64::try_from(n).ok());
                    let within = match (far, write.bytes(), size.as_u64()) {
                        (Some(far), Some(bytes), Some(size)) => {
                            let end = far.checked_add(bytes);
                            Bool::from_bool(end.is_some_and(|end| end <= size))
                        }
                        _ => Bool::and(&[
                            write.offset.value.ge(&way.offset.value),
                            end.le(&way.offset.value + size),
                        ]),
                    };
                    let mut all = vec![way.when.clone(), within];
                    if !std::rc::Rc::ptr_eq(region, &write.region) {
                        all.push(region.id.eq(&write.region.id));
                    }
                    all.retain(|b| !certain(b));
                    inside.push(encode::all(&all));
                }
            }
            if !inside.iter().any(certain) {
                bad.push(Bool::and(&[&write.when, &encode::any(&inside).not()]));
            }
        }
        for (p, arg) in contract.params.iter().zip(scope.args) {
            let Some(refers) = &p.refers else { continue };
            match (refers.what, &arg.pointer().ways[0].base) {
                (Referred::Object, _) if after.log.is_some() => {
                    let valid = valid_contents(symbols, after, arg.pointer(), &refers.ty)?;
                    if !certain(&valid) {
                        bad.push(valid.not());
                    }
                }
                (Referred::Place, Base::Own(n)) => {
                    let whole = |(at, cell): (&u64, &crate::memory::Cell)| {
                        allowed.iter().any(|(place, size)| {
                            let way = &place.pointer().ways[0];
                            let from =
                                way.offset.known.as_ref().and_then(|n| u64::try_from(n).ok());
                            let end = from.zip(size.as_u64()).map(|(from, size)| from + size);
                            way.base == Base::Own(*n)
                                && from.is_some_and(|from| from <= *at)
                                && end.is_some_and(|end| at + cell.bytes <= end)
                        })
                    };
                    let others = after.own[n].cells.iter().filter(|c| !whole(*c));
                    bad.extend(others.map(|(_, cell)| cell.written.clone()));
                }
                _ => {}
            }
        }
        bad.retain(|b| !never(b));
        Ok(bad)
    }

    /// The cases of the contract that allow an exception.
    fn allowing(&self, kind: &str) -> impl Iterator<Item = &'a checked::Case> {
        let raised = checked::Outcome::Raises(kind.into());
        self.contract.into_iter().flat_map(|c| &c.cases).filter(move |c| c.outcome == raised)
    }

    /// Goes around the loops a few times, for real, with the questions that a
    /// proof left open.
    fn look_for_mistakes(&self, whole: bool, findings: &mut [Finding], open: &[usize]) {
        if self.options.limits.left().is_none() {
            return;
        }
        let mut symbols = Symbols::new(self.package, whole);
        symbols.unfold = AROUND as u32 + 2;
        let Ok(attempt) = self.attempt(&symbols, Loops::Unroll(AROUND)) else { return };
        let small = symbols.small();
        let mut small = vec![small.first().cloned().unwrap_or_default()];
        if let Some(quiet) = self.quietly(&attempt.execution) {
            small.insert(0, [&small[0][..], &[quiet]].concat());
        }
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
                for (turn, small) in (0..).zip(&small) {
                    let run = |model: &Model| self.confirmed(&attempt, question, model).ok();
                    if let Some(found) = attempt.find(question, (turn, small), &options, run) {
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

    /// A small counterexample without other tasks, run to be sure of it.
    fn small_example(&self, attempt: &Attempt, question: &Question) -> Option<Counterexample> {
        let options = Options { cross_check: false, ..self.options.clone() };
        (0..).zip(attempt.execution.symbols.small()).find_map(|(turn, mut small)| {
            small.extend(self.quietly(&attempt.execution));
            let run = |model: &Model| self.confirmed(attempt, question, model).ok();
            attempt.find(question, (turn, &small), &options, run)
        })
    }

    /// The counterexample in a model, or a better one.
    fn example(&self, attempt: &Attempt, question: &Question, model: &Model) -> Outcome {
        if let Some(found) = self.small_example(attempt, question) {
            return Outcome::Refuted(found);
        }
        match self.confirmed(attempt, question, model) {
            Ok(found) => Outcome::Refuted(found),
            Err(_) if attempt.execution.symbols.approximate.get() => {
                Outcome::Unknown("it depends on an operation on bits that is not modeled".into())
            }
            Err(_) if attempt.execution.symbols.shared.get() => {
                Outcome::Unknown("it depends on what other tasks do at the same time".into())
            }
            Err(reason) => Outcome::Unknown(reason),
        }
    }

    /// An example cannot say what other tasks do, so it is one without them.
    fn quietly(&self, execution: &Execution) -> Option<Bool> {
        let symbols = execution.symbols;
        symbols.shared.get().then(|| symbols.quiet.clone())
    }

    /// Tries again with sums that are written out further. A wrong value for the
    /// rest of a sum is what makes most examples useless.
    fn longer_example(
        &self,
        attempt: &Attempt,
        question: &Question,
        whole: bool,
    ) -> Option<Counterexample> {
        let symbols = attempt.execution.symbols;
        if symbols.counts.borrow().is_empty() && symbols.uses.borrow().open.is_empty() {
            return None;
        }
        let position = attempt.questions.iter().position(|q| std::ptr::eq(q, question))?;
        let mut symbols = Symbols::new(self.package, whole);
        symbols.unfold = TERMS;
        let attempt = self.attempt(&symbols, Loops::Cut).ok()?;
        let question = attempt.questions.get(position)?;
        let options = Options { cross_check: false, ..self.options.clone() };
        let run = |model: &Model| self.confirmed(&attempt, question, model).ok();
        (0..)
            .zip(&symbols.small())
            .find_map(|(turn, small)| attempt.find(question, (turn, small), &options, run))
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
        let ghosts = attempt.execution.tracked.iter().map(|t| t.ghost(model));
        interpreter.claims = attempt.execution.not_yet();
        interpreter.followed = attempt.execution.followed.clone();
        interpreter.summed = attempt.execution.summed.clone();
        interpreter.ghosts = ghosts.collect::<Option<_>>().ok_or_else(unreadable)?;
        let end = interpreter.run(self.program, values.clone());
        let start = &interpreter.start;
        let allowed = self
            .contract
            .is_none_or(|c| required(self.package, self.contracts, c, &values, start) == Ok(true));
        if !self.shows(&question.what, &values, &end, &interpreter) || !allowed {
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
    fn shows(&self, what: &What, inputs: &[Value], end: &End, ran: &Interpreter) -> bool {
        let mut given = Given::new(inputs, &ran.start, &ran.memory);
        if let End::Returned(result) = end {
            given.result = Some(result);
        }
        // Nothing holds about what is not there.
        let broken = |holds: Result<bool, String>| match holds {
            Ok(holds) => !holds,
            Err(reason) => missing(&reason),
        };
        match (what, end) {
            (What::Check(wanted), End::Failed { check, .. }) => check == wanted,
            (What::Requires { callee, condition }, End::Unmet { callee: c, condition: n, .. }) => {
                (c, n) == (callee, condition)
            }
            (What::Object { callee, param }, End::NoObject { callee: c, param: n, .. }) => {
                (c, n) == (callee, param)
            }
            (What::Rule { callee, rule }, End::Ruleless { callee: c, rule: n, .. }) => {
                (c, n) == (callee, rule)
            }
            (What::Kept(i), End::Returned(_)) => {
                broken(given.holds(&self.contract.expect("it has rules").kept[*i].truth))
            }
            (What::Changes, End::Returned(_) | End::Raised { .. }) => {
                self.changed_wrongly(&given, ran)
            }
            (What::Claim { id, claim, .. }, End::Broken { id: i, claim: n, .. }) => {
                (i, n) == (id, claim)
            }
            (What::Step(ty), End::Misstep { ty: t, .. }) => t == ty,
            (What::Stays { ty, rule }, End::Unkept { ty: t, rule: n, .. }) => (t, n) == (ty, rule),
            (What::Race(ty), End::Race { ty: t, .. }) => t == ty,
            (What::Held(ty), End::Returned(_) | End::Raised { .. }) => ran.loses(ty),
            (What::Raises(wanted), End::Raised { kind, .. }) => {
                kind == wanted
                    && self.allowing(kind).all(|case| given.holds(&case.when) == Ok(false))
            }
            (What::Case(i), End::Returned(result)) => {
                let case = &self.contract.expect("it has cases").cases[*i];
                let wrong = match &case.outcome {
                    checked::Outcome::Returns(v) => broken(given.compute(v).map(|v| v == *result)),
                    checked::Outcome::Such(t) => broken(given.holds(t)),
                    checked::Outcome::Raises(_) => true,
                    checked::Outcome::Unspecified => false,
                };
                given.holds(&case.when) == Ok(true) && wrong
            }
            _ => false,
        }
    }

    /// Whether a run has written to something that the contract does not
    /// mention, or left an object without a value.
    fn changed_wrongly(&self, given: &Given, ran: &Interpreter) -> bool {
        let contract = self.contract.expect("it says what changes");
        let mut allowed = vec![];
        for (place, ty) in changed(contract) {
            let (Ok(Value::Ptr(pointer)), Some(size)) =
                (given.compute(&place), ty.size(self.package))
            else {
                return false;
            };
            allowed.push((pointer, size));
        }
        let outside = ran.memory.writes.iter().any(|(id, from, to)| {
            !allowed.iter().any(|(pointer, size)| match &pointer.base {
                crate::value::Base::Given(block) => {
                    block.id == *id && pointer.offset <= *from && *to <= pointer.offset + size
                }
                _ => false,
            })
        });
        let params = contract.params.iter().zip(given.args);
        outside
            || params.clone().any(|(p, arg)| match (&p.refers, arg) {
                (Some(Refers { ty, what: Referred::Object }), Value::Ptr(pointer)) => {
                    !ran.memory.has_contents(self.package, pointer, ty)
                }
                (Some(Refers { ty, what: Referred::Place }), Value::Ptr(pointer)) => {
                    let size = ty.size(self.package).unwrap_or(0);
                    (0..size).any(|at| {
                        let place =
                            crate::value::Pointer { base: pointer.base.clone(), offset: at };
                        ran.memory.is_written(&place, 1)
                            && !allowed.iter().any(|(p, n)| {
                                p.base == place.base && p.offset <= at && at < p.offset + n
                            })
                    })
                }
                _ => false,
            })
    }
}

/// When a case applies but the function returns something else. Exceptions are
/// looked at elsewhere.
fn wrong(case: &checked::Case, scope: &Scope, exits: &Exits) -> Encoded<Vec<Bool>> {
    let applies = scope.truth(&case.when)?;
    let after = exits.returned.as_ref().map(|(_, result, after)| {
        let mut scope = Scope::new(scope.symbols, scope.args).in_memory(scope.before, after);
        scope.result = Some(result);
        scope
    });
    let after = || after.as_ref().expect("it returns");
    let wrong = match (&case.outcome, &exits.returned) {
        // It never returns, so it never returns something wrong.
        (_, None) | (checked::Outcome::Unspecified, _) => Bool::from_bool(false),
        (checked::Outcome::Raises(_), Some((when, ..))) => when.clone(),
        (checked::Outcome::Returns(v), Some((when, result, _))) => {
            Bool::and(&[when, &after().is(v, result)?.not()])
        }
        (checked::Outcome::Such(t), Some((when, ..))) => {
            Bool::and(&[when, &after().truth(t)?.not()])
        }
    };
    Ok(vec![applies, wrong])
}
