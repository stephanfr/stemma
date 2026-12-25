//! `stemma check`: proves the checks in a package's functions.

use std::collections::{BTreeMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use clap::Args;
use stemma_core::ast::{Package, Program};
use stemma_engine::{
    Contracts, Counterexample, Finding, Free, Options, Outcome, Report, Verdict, What, check,
};
use stemma_spec::checked;

use crate::diff::ending;
use crate::replay::Replay;
use crate::specs::Specs;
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
    /// A chapter with contracts and definitions. Can be given more than once
    #[arg(long = "spec", value_name = "FILE")]
    specs: Vec<PathBuf>,
    #[command(flatten)]
    replay: Replay,
}

impl Check {
    pub fn run(self) -> Result {
        let (package, _) = files::package(&self.package)?;
        let specs = Specs::read(&self.specs, &package)?;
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

        let options = Options { cross_check: self.cross_check, ..Options::default() };
        if !specs.examine(&package, &options) {
            println!("nothing is proved with contracts that are wrong themselves");
            return Ok(false);
        }
        let contracts = specs.by_instance();
        let mut reports = check_all(&package, &programs, &contracts, &options);
        // A proof counts only if the contracts it relies on are proved as well.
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
            reports.extend(check_all(&package, &more, &contracts, &options));
            programs.extend(more);
        }
        let open = unproved(&package, &reports, &contracts);
        let relied: HashSet<&str> =
            reports.iter().flat_map(|r| &r.relies_on).map(String::as_str).collect();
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
        let [proved, refuted, unknown, unsupported, assumed] = counts;
        let assumed_text = if assumed > 0 { format!(", {assumed} assumed") } else { String::new() };
        println!(
            "{proved} proved, {refuted} refuted, {unknown} unknown, {} unsupported{assumed_text}",
            unsupported + gaps.len()
        );
        Ok(proved + assumed == reports.len()
            && gaps.is_empty()
            && open.is_empty()
            && specs.untranslated().is_empty())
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
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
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
    let contracts = specs.by_instance();
    for Finding { what, instance, source, outcome } in &report.findings {
        let mut at = place(package, *source);
        let text = match what {
            What::Check(id) => {
                let check = package.checks.iter().find(|c| c.id == *id);
                format!("{} ({id})", check.map_or("", |c| &c.description))
            }
            What::Raises(kind) if contracts.contains_key(report.instance.as_str()) => {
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
            What::Case(i) => {
                at = specs.place(instance, contracts[instance.as_str()].cases[*i].at);
                "The function does what this case says".to_string()
            }
        };
        let within = match *instance == report.instance {
            true => String::new(),
            false => format!(", in {instance}"),
        };
        let head = format!("{at}{within}: {text}");
        match outcome {
            Outcome::Proved => {}
            Outcome::Refuted(c) => {
                lines.push(head);
                lines.push(format!("  is false for {}", inputs(package, c)));
                if matches!(what, What::Case(_) | What::Kept(_)) {
                    lines.push(format!("  where it {}", ending(package, &c.end)));
                }
            }
            Outcome::Unknown(reason) => {
                lines.push(head);
                lines.push(format!("  could not be decided: {reason}"));
            }
        }
    }
    let mut assumptions: Vec<_> = report
        .assumptions
        .iter()
        .map(|(reason, _, source)| format!("assumes {reason:?} at {}", place(package, *source)))
        .collect();
    assumptions.dedup();
    lines.extend(assumptions);
    lines
}
