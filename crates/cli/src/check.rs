//! `stemma check`: proves the checks in a package's functions.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use clap::Args;
use stemma_core::ast::{Package, Program};
use stemma_engine::{Counterexample, Finding, Options, Outcome, Report, Verdict, What, check};

use crate::replay::Replay;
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
    #[command(flatten)]
    replay: Replay,
}

impl Check {
    pub fn run(self) -> Result {
        let (package, _) = files::package(&self.package)?;
        let programs = match &self.function {
            Some(wanted) => find(&package, wanted),
            None => package.programs.iter().collect(),
        };
        // A function that was not translated has only a gap.
        let named = |s: &str| self.function.as_ref().is_none_or(|w| s.contains(w.as_str()));
        let name = |id: &str| {
            let symbol = package.symbols.iter().find(|s| s.id == id);
            symbol.map_or(id, |s| s.name.as_str()).to_string()
        };
        let mut gaps: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for gap in package.gaps.iter().filter(|g| g.instance.is_none() && named(&name(&g.symbol))) {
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
        let reports = check_all(&package, &programs, &options);
        let mut counts = [0usize; 4];
        let mut tests = 0;
        let details = self.all || self.function.is_some();
        for (program, report) in programs.iter().zip(&reports) {
            counts[report.verdict as usize] += 1;
            let refuted = matches!(report.verdict, Verdict::Refuted | Verdict::Unknown);
            if !details && !refuted {
                continue;
            }
            println!("{:<12} {}", word(report.verdict), display_name(&package, program));
            for line in describe(&package, report) {
                println!("    {line}");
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
        let [proved, refuted, unknown, unsupported] = counts;
        println!(
            "{proved} proved, {refuted} refuted, {unknown} unknown, {} unsupported",
            unsupported + gaps.len()
        );
        Ok(proved == reports.len() && gaps.is_empty())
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

pub fn check_all(package: &Package, programs: &[&Program], options: &Options) -> Vec<Report> {
    in_parallel(programs, |program| check(package, program, options))
}

fn word(verdict: Verdict) -> &'static str {
    match verdict {
        Verdict::Proved => "proved",
        Verdict::Refuted => "refuted",
        Verdict::Unknown => "unknown",
        Verdict::Unsupported => "unsupported",
    }
}

pub fn place(package: &Package, source: u32) -> String {
    let l = &package.source_map[source as usize - 1].location;
    format!("{}:{}:{}", l.file, l.begin.line, l.begin.column)
}

pub fn inputs(counterexample: &Counterexample) -> String {
    let named = counterexample
        .inputs
        .iter()
        .map(|(p, value)| format!("{} = {value}", p.source_name.as_deref().unwrap_or(&p.name)));
    let mut all: Vec<_> = named.collect();
    for ((_, block, _), value) in &counterexample.choices {
        all.push(format!("an arbitrary value in {block} = {value}"));
    }
    if all.is_empty() { "every run".into() } else { all.join(", ") }
}

fn describe(package: &Package, report: &Report) -> Vec<String> {
    let mut lines = vec![];
    if let Some(unsupported) = &report.unsupported {
        let at = unsupported.source.map(|s| place(package, s) + ": ").unwrap_or_default();
        lines.push(format!("{at}{}", unsupported.reason));
    }
    for Finding { what, instance, source, outcome } in &report.findings {
        let what = match what {
            What::Check(id) => {
                let check = package.checks.iter().find(|c| c.id == *id);
                format!("{} ({id})", check.map_or("", |c| &c.description))
            }
            What::Raises(kind) => format!("No exception leaves the function ({kind})"),
        };
        let within = match *instance == report.instance {
            true => String::new(),
            false => format!(", in {instance}"),
        };
        let head = format!("{}{within}: {what}", place(package, *source));
        match outcome {
            Outcome::Proved => {}
            Outcome::Refuted(c) => {
                lines.push(head);
                lines.push(format!("  is false for {}", inputs(c)));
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
