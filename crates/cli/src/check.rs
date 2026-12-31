//! `stemma check`: proves the checks in a package's functions.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::ffi::OsString;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use clap::Args;
use stemma_core::ast::{Package, Program};
use stemma_engine::{
    Contracts, Counterexample, Finding, Free, Options, Outcome, Report, Verdict, What, check,
    check_some,
};
use stemma_spec::checked;
use stemma_spec::syntax::Met;

use crate::diff::{ending, type_name};
use crate::helpers::{FLAG, Helpers, answer};
use crate::replay::Replay;
use crate::specs::Specs;
use crate::times::{Times, table};
use crate::{Result, files};

#[derive(Args)]
pub struct Check {
    package: PathBuf,
    /// Only the functions with this name, or with it in their name
    function: Option<String>,
    /// Also ask a second solver, and count it as unknown if the two disagree
    #[arg(long)]
    cross_check: bool,
    /// List every function, not only those that fail
    #[arg(long)]
    all: bool,
    /// Only the functions that have a contract, and what their proofs rely on
    #[arg(long, requires = "specs", conflicts_with = "function")]
    contracts: bool,
    /// Do not check the functions whose contracts the proofs rely on. The result counts only if those are proved too
    #[arg(long, requires = "function")]
    only: bool,
    /// Only ask what has this in its line of the report, such as `chapter.md:31:`. Implies --only, and never proves a function
    #[arg(long, value_name = "TEXT", requires = "function")]
    question: Option<String>,
    /// Give each function so many seconds. What is open by then is unknown
    #[arg(long, value_name = "SECONDS", value_parser = clap::value_parser!(u64).range(1..))]
    within: Option<u64>,
    /// Also list the slowest functions, and what took them so long
    #[arg(long)]
    times: bool,
    /// A chapter with contracts and definitions. Can be given more than once
    #[arg(long = "spec", value_name = "FILE")]
    specs: Vec<PathBuf>,
    #[command(flatten)]
    replay: Replay,
    /// Answer questions on standard input. The command starts itself this way
    #[arg(long, hide = true, requires = "specs")]
    answer: bool,
}

impl Check {
    pub fn run(self) -> Result {
        let (package, _) = files::package(&self.package)?;
        let specs = Specs::read(&self.specs, &package)?;
        let options = Options { cross_check: self.cross_check, ..Options::default() };
        if self.answer {
            return std::thread::scope(|scope| {
                let thread = std::thread::Builder::new().stack_size(stemma_engine::STACK);
                let work = || {
                    let contracts = specs.by_instance();
                    answer(&package, &specs, &contracts, &options).map_err(|e| e.to_string())
                };
                thread.spawn_scoped(scope, work)?.join().expect("answering does not panic")?;
                Ok(true)
            });
        }
        let mut programs = match &self.function {
            Some(wanted) => find(&package, wanted),
            None => package.programs.iter().collect(),
        };
        if self.contracts {
            let known = specs.by_instance();
            programs.retain(|p| known.contains_key(p.instance.as_str()));
        }
        // A function that was not translated has only a gap.
        let named = |s: &str| self.function.as_ref().is_none_or(|w| s.contains(w.as_str()));
        let name = |id: &str| {
            let symbol = package.symbols.iter().find(|s| s.id == id);
            symbol.map_or(id, |s| s.name.as_str()).to_string()
        };
        let mut gaps: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let gone = package.gaps.iter().filter(|g| g.instance.is_none() && !self.contracts);
        for gap in gone.filter(|g| named(&name(&g.symbol))) {
            let what = format!("{}: {}", gap.reason, gap.explanation);
            gaps.entry(gap.symbol.clone()).or_default().push(what);
        }
        if programs.is_empty() && gaps.is_empty() {
            return match &self.function {
                Some(wanted) => Err(format!("no function matches {wanted:?}").into()),
                None => Err("the package has no functions".into()),
            };
        }

        let helpers = self.helpers();
        const WRONG: &str = "nothing is proved with contracts that are wrong themselves";
        if self.function.is_none() && !specs.examine(&package, &options, Some(&helpers), None) {
            println!("{WRONG}");
            return Ok(false);
        }
        let contracts = specs.by_instance();
        let check_all = |programs: &[&Program]| {
            // To start helpers takes a moment too.
            // They know nothing of a limit.
            let helped = !self.specs.is_empty()
                && self.within.is_none()
                && self.question.is_none()
                && programs.len() >= HELPED;
            in_parallel(programs, |program| {
                if helped && let Some(settled) = helpers.check(&program.instance) {
                    return settled;
                }
                let mut options = options.clone();
                options.limits.until =
                    self.within.map(|seconds| Instant::now() + Duration::from_secs(seconds));
                let report = match &self.question {
                    None => check(&package, program, &contracts, &options),
                    Some(text) => {
                        let wanted = |what: &What, instance: &str, source| {
                            let asked = (what, instance, source);
                            question(&package, &program.instance, &specs, asked).contains(text)
                        };
                        check_some(&package, program, &contracts, &options, Some(&wanted))
                    }
                };
                let times = Times::of(&package, &specs, &report);
                (report, times)
            })
        };
        let (mut reports, mut times): (Vec<_>, Vec<_>) = check_all(&programs).into_iter().unzip();
        // A proof counts only if the contracts it relies on are proved as well.
        let mut left: HashSet<&str> = HashSet::new();
        loop {
            let known: HashSet<&str> = programs.iter().map(|p| p.instance.as_str()).collect();
            let relied: HashSet<&str> =
                reports.iter().flat_map(|r| &r.relies_on).map(String::as_str).collect();
            let more: Vec<&Program> = package
                .programs
                .iter()
                .filter(|p| relied.contains(&*p.instance) && !known.contains(&*p.instance))
                .collect();
            if more.is_empty() {
                break;
            }
            if self.only || self.question.is_some() {
                left = more.iter().map(|p| p.instance.as_str()).collect();
                break;
            }
            for (report, time) in check_all(&more) {
                reports.push(report);
                times.push(time);
            }
            programs.extend(more);
        }
        let open = unproved(&package, &reports, &contracts);
        let relied: HashSet<&str> =
            reports.iter().flat_map(|r| &r.relies_on).map(String::as_str).collect();
        // For a few functions, only the contracts that matter to them are examined.
        let callees = relied.iter().copied().filter(|c| !left.contains(c));
        let used = programs.iter().map(|p| p.instance.as_str()).chain(callees);
        if self.function.is_some()
            && !specs.examine(&package, &options, Some(&helpers), Some(&used.collect()))
        {
            println!("{WRONG}");
            return Ok(false);
        }
        let mut counts = [0usize; 5];
        let mut tests = 0;
        let details = self.all || self.function.is_some();
        for (program, report) in programs.iter().zip(&reports) {
            counts[report.verdict as usize] += 1;
            let refuted = matches!(report.verdict, Verdict::Refuted | Verdict::Unknown);
            let contract = contracts.get(program.instance.as_str());
            let missed =
                open.contains(&*program.instance) && relied.contains(program.instance.as_str());
            if !details && !refuted && contract.is_none() && !missed {
                continue;
            }
            println!("{:<12} {}", word(report.verdict), display_name(&package, program));
            if report.for_valid {
                println!("    has no contract, so this is about all valid arguments");
            }
            if self.question.is_some() {
                for f in &report.findings {
                    let how = match f.outcome {
                        Outcome::Proved => "holds",
                        Outcome::Refuted(_) => "is wrong",
                        Outcome::Unknown(_) => "is open",
                    };
                    let asked = question(&package, &report.instance, &specs, f.asked());
                    println!("    {how} after {:.1} s: {asked}", f.time.as_secs_f64());
                }
                let (asked, others) = (report.findings.len(), report.unasked);
                println!("    asked {asked} of {} questions, so it is not proved", asked + others);
            }
            for line in describe(&package, report, &specs) {
                println!("    {line}");
            }
            for case in contract.iter().flat_map(|c| &c.cases) {
                if case.outcome == checked::Outcome::Unspecified {
                    println!("    left open by {}", specs.place(&program.instance, case.at));
                }
            }
            for callee in report.relies_on.iter().filter(|c| open.contains(c.as_str())) {
                println!("    counts only if {callee} keeps its contract, which is not proved");
            }
            let unchecked: BTreeSet<&str> = report
                .relies_on
                .iter()
                .filter(|c| left.contains(c.as_str()))
                .filter_map(|c| contracts.get(c.as_str()))
                .filter(|c| c.assumed.is_none())
                .map(|c| c.function.as_str())
                .collect();
            if !unchecked.is_empty() {
                let all = unchecked.into_iter().collect::<Vec<_>>().join(", ");
                println!("    counts only if these keep their contracts, not checked now: {all}");
            }
            for one in trusted(&package, &program.instance, &reports, &contracts) {
                println!("    takes on trust: {one}");
            }
            for finding in &report.findings {
                let (Outcome::Refuted(c), What::Check(check)) = (&finding.outcome, &finding.what)
                else {
                    continue;
                };
                tests += 1;
                let values: Vec<_> = c.inputs.iter().map(|(_, v)| v.clone()).collect();
                if let Some(line) = self.replay.write(tests, &program.instance, check, &values)? {
                    println!("    test: {line}");
                }
            }
        }
        if details {
            for (symbol, reasons) in &gaps {
                println!("{:<12} {}", word(Verdict::Unsupported), name(symbol));
                reasons.iter().for_each(|reason| println!("    {reason}"));
            }
        }
        for (file, at, function) in specs.untranslated() {
            println!("{file}:{}: {function} is not translated, so nothing is proved", at.line);
        }
        // Of a few functions alone one cannot tell.
        let all_met =
            self.function.is_some() || requirements(&package, &specs, &reports, &contracts, &open);
        let [proved, refuted, unknown, unsupported, assumed] = counts;
        let assumed_text = if assumed > 0 { format!(", {assumed} assumed") } else { String::new() };
        println!(
            "{proved} proved, {refuted} refuted, {unknown} unknown, {} unsupported{assumed_text}",
            unsupported + gaps.len()
        );
        if self.times {
            let names = programs.iter().map(|p| display_name(&package, p));
            table(names.zip(times).collect()).iter().for_each(|line| println!("{line}"));
        }
        Ok(proved + assumed == reports.len()
            && gaps.is_empty()
            && open.is_empty()
            && all_met
            && specs.untranslated().is_empty())
    }
}

/// From so many functions on, helpers save time.
pub const HELPED: usize = 4;

impl Check {
    fn helpers(&self) -> Helpers {
        let mut args: Vec<OsString> = vec!["check".into(), FLAG.into()];
        if self.cross_check {
            args.push("--cross-check".into());
        }
        for file in &self.specs {
            args.extend(["--spec".into(), file.into()]);
        }
        args.push(self.package.clone().into());
        Helpers::new(args)
    }
}

/// An exact match wins over partial ones.
pub fn find<'a>(package: &'a Package, wanted: &str) -> Vec<&'a Program> {
    let matching = |test: &dyn Fn(&str) -> bool| -> Vec<&Program> {
        let named = |p: &&Program| test(&p.instance) || test(symbol_name(package, p));
        package.programs.iter().filter(named).collect()
    };
    let exact = matching(&|name| name == wanted);
    if exact.is_empty() { matching(&|name| name.contains(wanted)) } else { exact }
}

pub fn symbol_name<'a>(package: &'a Package, program: &'a Program) -> &'a str {
    let symbol = package.symbols.iter().find(|s| s.id == program.symbol);
    symbol.map_or(&program.instance, |s| &s.name)
}

/// With the instance if the name alone does not say which one is meant.
pub fn display_name(package: &Package, program: &Program) -> String {
    let name = symbol_name(package, program);
    let same = package.programs.iter().filter(|p| symbol_name(package, p) == name);
    if same.count() > 1 { format!("{name} [{}]", program.instance) } else { name.into() }
}

/// Runs a job for each item on all processors. The results keep the order.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], job: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(items.len());
    let next = AtomicUsize::new(0);
    let work = || {
        let mut done = vec![];
        while let Some((i, item)) = {
            let i = next.fetch_add(1, Ordering::Relaxed);
            items.get(i).map(|item| (i, item))
        } {
            done.push((i, job(item)));
        }
        done
    };
    let mut results: Vec<(usize, R)> = std::thread::scope(|scope| {
        let start = |_| {
            let thread = std::thread::Builder::new().stack_size(stemma_engine::STACK);
            thread.spawn_scoped(scope, work).expect("the system can start a thread")
        };
        let workers: Vec<_> = (0..threads).map(start).collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker panicked")).collect()
    });
    results.sort_by_key(|(i, _)| *i);
    results.into_iter().map(|(_, result)| result).collect()
}

pub fn check_all(
    package: &Package,
    programs: &[&Program],
    contracts: &Contracts,
    options: &Options,
) -> Vec<Report> {
    in_parallel(programs, |program| check(package, program, contracts, options))
}

/// The functions for which something is still open: those not proved, and those
/// that rely on the contract of such a function.
pub fn unproved<'a>(
    package: &'a Package,
    reports: &'a [Report],
    contracts: &Contracts<'a>,
) -> HashSet<&'a str> {
    let done = |r: &&Report| matches!(r.verdict, Verdict::Proved | Verdict::Assumed);
    let mut open: HashSet<&str> =
        reports.iter().filter(|r| !done(r)).map(|r| r.instance.as_str()).collect();
    let translated = |name: &str| package.programs.iter().any(|p| p.instance == name);
    open.extend(
        contracts.iter().filter(|(i, c)| c.assumed.is_none() && !translated(i)).map(|c| c.0),
    );
    loop {
        let relies = |r: &&Report| r.relies_on.iter().any(|c| open.contains(c.as_str()));
        let more: Vec<&str> = reports
            .iter()
            .filter(relies)
            .map(|r| r.instance.as_str())
            .filter(|i| !open.contains(i))
            .collect();
        if more.is_empty() {
            return open;
        }
        open.extend(more);
    }
}

/// Prints how each requirement stands and what its proof takes on trust.
/// `false` if one is neither proved nor openly left out.
fn requirements(
    package: &Package,
    specs: &Specs,
    reports: &[Report],
    contracts: &Contracts,
    open: &HashSet<&str>,
) -> bool {
    let (mut proved, mut assumed, mut unmet, mut left) = (0, 0, 0, 0);
    for (_, r) in specs.requirements() {
        let mut lines = vec![];
        let mut trust = BTreeSet::new();
        let mut is_assumed = false;
        let names = match &r.met {
            Met::By(names) => names,
            Met::Not(reason) => {
                println!("requirement  {}: not met because {reason}", r.name);
                unmet += 1;
                continue;
            }
        };
        for name in names {
            let mut all = specs.named(name).peekable();
            if all.peek().is_none() {
                lines.push(format!("{name} has no contract that applies"));
            }
            for c in all {
                if let Some(reason) = &c.assumed {
                    is_assumed = true;
                    trust.insert(format!("{name}, because {reason}"));
                }
                trust.extend(trusted(package, &c.instance, reports, contracts));
                let report = reports.iter().find(|r| r.instance == c.instance);
                match report.map(|r| r.verdict) {
                    Some(Verdict::Proved | Verdict::Assumed)
                        if open.contains(c.instance.as_str()) =>
                    {
                        lines.push(format!("{name} rests on something that is not proved"));
                    }
                    Some(Verdict::Proved | Verdict::Assumed) => {}
                    Some(other) => lines.push(format!("{name} is {}", word(other))),
                    None if c.assumed.is_some() => {}
                    None => lines.push(format!("{name} has no code here")),
                }
            }
        }
        let (how, count) = match (lines.is_empty(), is_assumed) {
            (true, false) => ("proved", &mut proved),
            (true, true) => ("assumed, not proved", &mut assumed),
            (false, _) => ("not proved", &mut left),
        };
        *count += 1;
        println!("requirement  {}: {how}", r.name);
        lines.iter().for_each(|line| println!("    {line}"));
        trust.iter().for_each(|one| println!("    takes on trust: {one}"));
    }
    if !specs.requirements().is_empty() {
        println!(
            "requirements: {proved} proved, {assumed} assumed, {unmet} not met on purpose, \
             {left} not proved"
        );
    }
    left == 0
}

/// What the proof of a function rests on without a proof, all the way down:
/// assumed contracts, and what the code itself says to assume.
fn trusted(
    package: &Package,
    instance: &str,
    reports: &[Report],
    contracts: &Contracts,
) -> BTreeSet<String> {
    let mut seen: HashSet<&str> = HashSet::from([instance]);
    let mut waiting = vec![instance];
    let mut found = BTreeSet::new();
    while let Some(name) = waiting.pop() {
        for report in reports.iter().filter(|r| r.instance == name) {
            for (reason, _, source) in &report.assumptions {
                found.insert(format!("{reason:?} at {}", place(package, *source)));
            }
            for callee in &report.relies_on {
                if !seen.insert(callee) {
                    continue;
                }
                let contract = contracts.get(callee.as_str());
                if let Some(reason) = contract.and_then(|c| c.assumed.as_deref()) {
                    found.insert(format!(
                        "{}, because {reason}",
                        contracts[callee.as_str()].function
                    ));
                }
                waiting.push(callee);
            }
        }
    }
    found
}

fn word(verdict: Verdict) -> &'static str {
    match verdict {
        Verdict::Proved => "proved",
        Verdict::Refuted => "refuted",
        Verdict::Unknown => "unknown",
        Verdict::Unsupported => "unsupported",
        Verdict::Assumed => "assumed",
    }
}

pub fn place(package: &Package, source: u32) -> String {
    let l = &package.source_map[source as usize - 1].location;
    format!("{}:{}:{}", l.file, l.begin.line, l.begin.column)
}

pub fn inputs(package: &Package, counterexample: &Counterexample) -> String {
    let shown = counterexample.shown(package).into_iter();
    let mut all: Vec<_> = shown.map(|(name, value)| format!("{name} = {value}")).collect();
    for (free, value) in &counterexample.choices {
        all.push(match free {
            Free::Havoc => format!("an arbitrary value = {value}"),
            Free::Result(callee) => format!("the result of {callee} = {value}"),
            Free::Raised(callee) => format!("what {callee} raises = {value}"),
            Free::Changed(callee) => format!("an object after {callee} = {value}"),
        });
    }
    if all.is_empty() { "every run".into() } else { all.join(", ") }
}

fn describe(package: &Package, report: &Report, specs: &Specs) -> Vec<String> {
    let mut lines = vec![];
    if let Some(unsupported) = &report.unsupported {
        let at = unsupported.source.map(|s| place(package, s) + ": ").unwrap_or_default();
        lines.push(format!("{at}{}", unsupported.reason));
    }
    for finding in &report.findings {
        let Finding { what, outcome, .. } = finding;
        let head = || question(package, &report.instance, specs, finding.asked());
        match outcome {
            Outcome::Proved => {}
            Outcome::Refuted(c) => {
                lines.push(head());
                lines.push(format!("  is false for {}", inputs(package, c)));
                if matches!(what, What::Case(_) | What::Kept(_)) {
                    lines.push(format!("  where it {}", ending(package, &c.end)));
                }
            }
            Outcome::Unknown(reason) => {
                lines.push(head());
                lines.push(format!("  could not be decided: {reason}"));
            }
        }
    }
    lines
}

/// What was asked, and where.
pub fn question(
    package: &Package,
    function: &str,
    specs: &Specs,
    (what, instance, source): (&What, &str, u32),
) -> String {
    let contracts = specs.by_instance();
    let mut at = place(package, source);
    let text = match what {
        What::Check(id) => {
            let check = package.checks.iter().find(|c| c.id == *id);
            format!("{} ({id})", check.map_or("", |c| &c.description))
        }
        What::Raises(kind) if contracts.contains_key(function) => {
            format!("Only what the contract allows is raised ({kind})")
        }
        What::Raises(kind) => format!("No exception leaves the function ({kind})"),
        What::Requires { callee, condition } => {
            let required = contracts[callee.as_str()].requires[*condition].0;
            format!("The call meets what {} requires", specs.place(callee, required))
        }
        What::Object { callee, param } => {
            let name = &contracts[callee.as_str()].params[*param].name;
            format!("The call gives {callee} an object for {name} that is there and has values")
        }
        What::Rule { callee, rule } => {
            let rule = specs.rule(&contracts[callee.as_str()].given[*rule]);
            format!("What the call gives {callee} keeps the rule in {rule}")
        }
        What::Kept(i) => {
            let rule = &contracts.about(instance).expect("it has rules").kept[*i];
            at = specs.rule(rule);
            format!("{} keeps the rule of its type", rule.about)
        }
        What::Changes => {
            "Only what the contract names is changed, and all of it has values".to_string()
        }
        What::Claim { id, claim, first } => {
            at = specs.claim(instance, id, *claim);
            let when = if *first { "when the loop begins" } else { "each time around" };
            format!("The claim about the loop holds {when}")
        }
        What::Step(ty) => {
            let ty = type_name(package, ty);
            format!("The atomic operation changes {ty} only as its type allows this task")
        }
        What::Stays { ty, rule } => {
            let rule = specs.rule(&contracts.objects[ty.as_str()][*rule]);
            let ty = type_name(package, ty);
            format!("After the atomic operation, {ty} keeps the rule in {rule}")
        }
        What::Race(ty) => {
            let ty = type_name(package, ty);
            format!("No other task can use these bytes of {ty} at the same time")
        }
        What::Held(ty) => {
            let ty = type_name(package, ty);
            format!("The ring of {ty} keeps all bytes that were at their places in it")
        }
        What::Case(i) => {
            at = specs.place(instance, contracts[instance].cases[*i].at);
            "The function does what this case says".to_string()
        }
    };
    let within = match instance == function {
        true => String::new(),
        false => format!(", in {instance}"),
    };
    format!("{at}{within}: {text}")
}
