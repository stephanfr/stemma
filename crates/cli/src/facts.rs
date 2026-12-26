//! `stemma facts`: tells a release build which checks it can leave out.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

use clap::{Args, Subcommand};
use stemma_core::ast::{Callee, Package, Program, StatementKind, View};
use stemma_core::facts::{self as file, Call, Caller, Code, Copy, Facts, Never};
use stemma_engine::copies::{self, Changes};
use stemma_engine::facts::{Fact, Found, facts};
use stemma_engine::{Contracts, Options, Unsupported, Verdict, key};

use crate::check::{check_all, in_parallel, place, symbol_name, unproved};
use crate::ingest::{changed, run_adapter};
use crate::json::Json;
use crate::specs::Specs;
use crate::{Result, files};

#[derive(Subcommand)]
pub enum FactsCommand {
    /// Find checks that no call from some place needs, and write them to a file
    /// for the release build. The build works without the file too
    Export(Export),
    /// List what a build with facts left out, from the reports it wrote
    Report(Report),
}

impl FactsCommand {
    pub fn run(self) -> Result {
        match self {
            FactsCommand::Export(command) => command.run(),
            FactsCommand::Report(command) => command.run(),
        }
    }
}

#[derive(Args)]
pub struct Export {
    /// The adapter, as for `stemma ingest`
    #[arg(long)]
    adapter: String,
    /// The adapter's configuration, with the flags of the release build and
    /// `"release": true`
    #[arg(long)]
    config: PathBuf,
    /// The facts file to write
    #[arg(long)]
    out: PathBuf,
    /// A directory for the packages that the facts are about
    #[arg(long)]
    work: PathBuf,
    /// Only calls from functions with this in their name. Can be given more
    /// than once
    #[arg(long, value_name = "NAME")]
    function: Vec<String>,
    /// A chapter with contracts, for the proof that a function is safe
    #[arg(long = "spec", value_name = "FILE")]
    specs: Vec<PathBuf>,
    /// Also ask a second solver, and drop each fact that it does not confirm
    #[arg(long)]
    cross_check: bool,
}

/// What a fact is worth in time.
const TIME: Duration = Duration::from_secs(2);

impl Export {
    pub fn run(self) -> Result {
        std::fs::create_dir_all(&self.work)?;
        let before = self.work.join("release.corepkg");
        run_adapter(&self.adapter, &self.config, &before, None)?;
        let (package, _) = files::package(&before)?;
        let wanted = |p: &&Program| {
            let name = symbol_name(&package, p);
            p.view == View::Contract
                && p.build_hash.is_some()
                && (self.function.is_empty()
                    || self.function.iter().any(|w| name.contains(w) || p.instance == *w))
        };
        let programs: Vec<&Program> = package.programs.iter().filter(wanted).collect();
        if programs.is_empty() {
            return Err("no release code: the configuration needs `\"release\": true`".into());
        }

        let limits = Options::default().limits;
        let options = Options {
            limits: stemma_engine::Limits { time: TIME, ..limits },
            cross_check: self.cross_check,
            ..Options::default()
        };
        let found = in_parallel(&programs, |p| facts(&package, p, &options));
        let mut with_facts: Vec<(&Program, Found)> = vec![];
        let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
        for (program, found) in programs.iter().zip(found) {
            match found {
                Ok(found) if !found.facts.is_empty() => with_facts.push((program, found)),
                Ok(_) => {}
                Err(Unsupported { reason, .. }) => {
                    // The names of functions differ, the reasons do not.
                    let short = reason.split(" of _Z").next().unwrap_or(&reason);
                    *reasons.entry(short.to_string()).or_default() += 1;
                }
            }
        }

        // Code that has undefined behavior may do anything, whatever was
        // proved about it.
        let specs = Specs::read(&self.specs, &package)?;
        let options = Options { cross_check: self.cross_check, ..Options::default() };
        if !specs.examine(&package, &options, None, None) {
            println!("nothing is proved with contracts that are wrong themselves");
            return Ok(false);
        }
        let contracts = specs.by_instance();
        let unsafe_ones = not_safe(&package, &with_facts, &contracts, &options);
        let all = with_facts.len();
        with_facts.retain(|(p, found)| {
            let hashed =
                |name: &String| release(&package, name).is_some_and(|p| p.build_hash.is_some());
            !unsafe_ones.contains(&*p.instance) && found.relies_on.iter().all(hashed)
        });
        println!(
            "{} functions looked at: {} cannot be followed, {} have no branch to decide, {} are not proved safe",
            programs.len(),
            reasons.values().sum::<usize>(),
            programs.len() - all - reasons.values().sum::<usize>(),
            all - with_facts.len(),
        );
        let mut reasons: Vec<_> = reasons.into_iter().collect();
        reasons.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
        for (reason, count) in reasons {
            println!("  {count} cannot be followed: {reason}");
        }

        let mut draft = Draft::new(&package, &options, &with_facts);
        with_facts.iter().for_each(|(p, _)| draft.add(p));
        // Some copies turned out not to be worth it.
        let callers = std::mem::take(&mut draft.facts.callers);
        let wanted = only(draft.facts, callers);
        let (request, answer) = (self.work.join("wanted.facts"), self.work.join("made.facts"));
        std::fs::write(&request, file::encode(&wanted))?;
        let after = self.work.join("changed.corepkg");
        changed(&self.adapter, &self.config, &after, &request, &answer)?;
        let made = file::read(&files::bytes(&answer)?)?;
        let (changed, _) = files::package(&after)?;
        let made = proved(&package, &changed, &wanted, made)?;

        // It appears under its name only when it is complete.
        let partial = self.out.with_extension("partial");
        std::fs::write(&partial, file::encode(&made))?;
        std::fs::rename(&partial, &self.out)?;
        list(&made);
        println!("{}: written", self.out.display());
        Ok(true)
    }
}

fn release<'a>(package: &'a Package, instance: &str) -> Option<&'a Program> {
    package.programs.iter().find(|p| p.instance == instance && p.view == View::Contract)
}

/// The functions whose own checks are not proved, or whose proof relies on a
/// contract that is not proved or only assumed.
fn not_safe<'a>(
    package: &'a Package,
    wanted: &[(&'a Program, Found)],
    contracts: &Contracts<'a>,
    options: &Options,
) -> HashSet<String> {
    let mut names: BTreeSet<&str> = wanted.iter().map(|(p, _)| p.instance.as_str()).collect();
    let mut reports = vec![];
    let mut looked_at: HashSet<String> = HashSet::new();
    while !names.is_empty() {
        // The contracts of others are proved of the code without checks.
        let first = reports.is_empty();
        let programs = package.programs.iter().filter(|p| {
            names.contains(p.instance.as_str()) && !(first && p.view == View::Contract)
        });
        let programs: Vec<&Program> = programs.collect();
        looked_at.extend(names.iter().map(|n| n.to_string()));
        let new = check_all(package, &programs, contracts, options);
        let relied: BTreeSet<String> = new.iter().flat_map(|r| r.relies_on.clone()).collect();
        reports.extend(new);
        let more = package.programs.iter().map(|p| p.instance.as_str());
        names = more.filter(|n| relied.contains(*n) && !looked_at.contains(*n)).collect();
    }
    // An assumed contract is no proof.
    for report in &mut reports {
        let assumed = |c: &String| contracts.get(c.as_str()).is_some_and(|c| c.assumed.is_some());
        if report.verdict == Verdict::Assumed || report.relies_on.iter().any(assumed) {
            report.verdict = Verdict::Unknown;
        }
    }
    unproved(package, &reports, contracts).into_iter().map(String::from).collect()
}

/// Puts facts together to copies and calls.
struct Draft<'a> {
    found: HashMap<&'a str, &'a Found>,
    /// The callers that are done, by instance.
    callers: HashMap<String, usize>,
    package: &'a Package,
    options: &'a Options,
    facts: Facts,
    code: HashMap<String, u32>,
}

impl<'a> Draft<'a> {
    fn new(package: &'a Package, options: &'a Options, found: &'a [(&'a Program, Found)]) -> Self {
        let found = found.iter().map(|(p, found)| (p.instance.as_str(), found)).collect();
        let facts = Facts {
            format_version: file::FORMAT_VERSION,
            target: package.header.target.clone(),
            build_config_hash: package.header.build_config_hash.to_vec(),
            ..Facts::default()
        };
        Draft { package, options, facts, found, callers: HashMap::new(), code: HashMap::new() }
    }

    fn code(&mut self, instance: &str) -> u32 {
        if let Some(n) = self.code.get(instance) {
            return *n;
        }
        let hash = release(self.package, instance).and_then(|p| p.build_hash);
        self.facts.code.push(Code {
            instance: instance.into(),
            build_hash: hash.expect("looked at before").to_vec(),
            name: String::new(),
        });
        let n = self.facts.code.len() as u32;
        self.code.insert(instance.into(), n);
        n
    }

    fn add(&mut self, program: &'a Program) {
        let Some(found) = self.found.get(program.instance.as_str()).copied() else { return };
        if self.callers.contains_key(&program.instance) {
            return;
        }
        let calls = self.calls(program, &[], &found.facts);
        // Nothing may be left, if the functions that it calls do it all.
        let mut proofs = vec![];
        self.proofs(program, &calls, &mut vec![], &found.facts, &mut proofs);
        let code = self.code(&program.instance);
        let relies_on = found.relies_on.iter().map(|name| self.code(name)).collect();
        self.callers.insert(program.instance.clone(), self.facts.callers.len());
        self.facts.callers.push(Caller { code, relies_on, calls, proofs, changed_hash: vec![] });
    }

    /// One for each branch that is decided, in the order of the list that
    /// `tree` gives.
    fn proofs(
        &self,
        caller: &Program,
        calls: &[Call],
        path: &mut Vec<(String, usize)>,
        facts: &[Fact],
        proofs: &mut Vec<String>,
    ) {
        for call in calls {
            path.push((call.block.clone(), call.statement as usize));
            let copy = &self.facts.copies[call.copy as usize - 1];
            for never in &copy.never {
                let fact = facts.iter().find(|f| f.path == *path && f.block == never.block);
                let fact = fact.expect("the copy was made for it");
                let key = key::fact(self.package, caller, fact, self.options);
                proofs.push(key[..8].iter().map(|b| format!("{b:02x}")).collect());
            }
            self.proofs(caller, &copy.calls, path, facts, proofs);
            path.pop();
        }
    }

    /// The calls in a program, reached by a path from the caller, that lead to
    /// some branch that is decided.
    fn calls(
        &mut self,
        program: &'a Program,
        path: &[(String, usize)],
        facts: &[Fact],
    ) -> Vec<Call> {
        let below = |f: &&Fact| f.path.len() > path.len() && f.path.starts_with(path);
        let next: BTreeSet<&(String, usize)> =
            facts.iter().filter(below).map(|f| &f.path[path.len()]).collect();
        let mut all = vec![];
        for site in next {
            let path = [path, std::slice::from_ref(site)].concat();
            let block = program.blocks.iter().find(|b| b.name == site.0);
            let statement = &block.expect("it was run").statements[site.1];
            let StatementKind::Call { callee: Callee::Direct(name), .. } = &statement.kind else {
                unreachable!("only calls lead anywhere")
            };
            let callee = release(self.package, name).expect("it was run");
            let never: Vec<Never> =
                facts.iter().filter(|f| f.path == path).map(|f| self.never(f)).collect();
            let calls = self.calls(callee, &path, facts);
            // What is true of every call of a function is done in the function
            // itself. A copy makes the program larger, so it has to be worth it.
            self.add(callee);
            let own = self.callers.get(&callee.instance).map(|n| &self.facts.callers[*n]);
            let own = own.map_or(0, |own| own.proofs.len());
            if never.len() + self.decided(&calls) < (2 * own).max(1) {
                continue;
            }
            let copy = Copy {
                never,
                calls,
                code: self.code(&callee.instance),
                name: String::new(),
                build_hash: vec![],
            };
            all.push(Call {
                block: site.0.clone(),
                statement: site.1 as u32,
                copy: self.copy(copy),
                source: place(self.package, statement.source),
                ..Call::default()
            });
        }
        all
    }

    /// How many branches these calls lead to that are decided.
    fn decided(&self, calls: &[Call]) -> usize {
        let one = |c: &Call| {
            let copy = &self.facts.copies[c.copy as usize - 1];
            copy.never.len() + self.decided(&copy.calls)
        };
        calls.iter().map(one).sum()
    }

    /// Calls that need the same changes share a copy.
    fn copy(&mut self, new: Copy) -> u32 {
        let same = |old: &Copy| {
            old.code == new.code && old.never == new.never && same_calls(&old.calls, &new.calls)
        };
        if let Some(n) = self.facts.copies.iter().position(same) {
            return n as u32 + 1;
        }
        self.facts.copies.push(new);
        self.facts.copies.len() as u32
    }

    fn never(&self, fact: &Fact) -> Never {
        Never {
            block: fact.block.clone(),
            value: fact.never,
            source: place(self.package, fact.source),
            block_number: 0,
        }
    }
}

fn same_calls(a: &[Call], b: &[Call]) -> bool {
    let site = |c: &Call| (c.block.clone(), c.statement, c.copy);
    a.iter().map(site).eq(b.iter().map(site))
}

/// Keeps only the callers for which everything that was made is proved to do
/// the same as before. `wanted` is what was asked for: the adapter's answer
/// says nothing about what had to be done.
fn proved(before: &Package, after: &Package, wanted: &Facts, made: Facts) -> Result<Facts> {
    let plain = |f: &Facts| {
        let mut f = f.clone();
        let calls = |calls: &mut Vec<Call>| {
            calls.iter_mut().for_each(|c| (c.block_number, c.instruction_number) = (0, 0));
        };
        f.code.iter_mut().for_each(|c| c.name.clear());
        for c in &mut f.copies {
            (c.name, c.build_hash) = (String::new(), vec![]);
            c.never.iter_mut().for_each(|n| n.block_number = 0);
            calls(&mut c.calls);
        }
        for c in &mut f.callers {
            c.changed_hash.clear();
            calls(&mut c.calls);
        }
        f
    };
    if plain(&made) != *wanted {
        return Err("the adapter answered with other facts than it was asked about".into());
    }
    let original = |code: u32| {
        let code = &wanted.code[code as usize - 1];
        release(before, &code.instance).expect("asked for")
    };
    let calls = |calls: &[Call]| -> HashMap<(String, usize), String> {
        let name = |c: &Call| made.copies[c.copy as usize - 1].name.clone();
        calls.iter().map(|c| ((c.block.clone(), c.statement as usize), name(c))).collect()
    };
    let compare = |code: u32, instance: &str, hash: &[u8], changes: &Changes| {
        let Some(new) = release(after, instance) else {
            return Err("it could not be translated".to_string());
        };
        if new.build_hash.is_none_or(|h| h != hash) {
            return Err("its hash is another one".into());
        }
        copies::same(original(code), new, changes)
    };
    let mut good = vec![];
    for (n, copy) in made.copies.iter().enumerate() {
        let never = copy.never.iter().map(|n| (n.block.clone(), n.value)).collect();
        let changes = Changes { never, calls: calls(&copy.calls) };
        let result = compare(copy.code, &copy.name, &copy.build_hash, &changes);
        if let Err(reason) = &result {
            println!("not used: {} is not proved equivalent: {reason}", copy.name);
        }
        let inner = copy.calls.iter().all(|c| (c.copy as usize) <= n && good[c.copy as usize - 1]);
        good.push(result.is_ok() && inner);
    }
    let mut callers = vec![];
    for caller in &made.callers {
        let instance = format!("{}.stemma", original(caller.code).instance);
        let changes = Changes { never: HashMap::new(), calls: calls(&caller.calls) };
        let result = compare(caller.code, &instance, &caller.changed_hash, &changes);
        if let Err(reason) = &result {
            println!("not used: {instance} is not proved equivalent: {reason}");
        }
        if result.is_ok() && caller.calls.iter().all(|c| good[c.copy as usize - 1]) {
            callers.push(caller.clone());
        }
    }
    Ok(only(made.clone(), callers))
}

/// The same facts with fewer callers, and only what those need.
fn only(all: Facts, callers: Vec<Caller>) -> Facts {
    let mut needed: BTreeSet<u32> = callers.iter().flat_map(|c| &c.calls).map(|c| c.copy).collect();
    for n in (1..=all.copies.len() as u32).rev() {
        if needed.contains(&n) {
            needed.extend(all.copies[n as usize - 1].calls.iter().map(|c| c.copy));
        }
    }
    let new: HashMap<u32, u32> = needed.iter().zip(1..).map(|(old, new)| (*old, new)).collect();
    let calls = |calls: &mut Vec<Call>| calls.iter_mut().for_each(|c| c.copy = new[&c.copy]);
    let copies = needed.iter().map(|n| {
        let mut copy = all.copies[*n as usize - 1].clone();
        calls(&mut copy.calls);
        copy
    });
    let copies = copies.collect();
    let mut callers: Vec<Caller> = callers.into_iter().filter(|c| !c.calls.is_empty()).collect();
    callers.iter_mut().for_each(|c| calls(&mut c.calls));
    Facts { copies, callers, ..all }
}

/// Every check that is left out, by the function that calls.
fn list(facts: &Facts) {
    let mut checks = 0;
    for caller in &facts.callers {
        println!("in {}", facts.code[caller.code as usize - 1].instance);
        let mut proofs = caller.proofs.iter();
        caller.calls.iter().for_each(|call| list_call(facts, call, 1, &mut proofs));
        checks += caller.proofs.len();
    }
    println!(
        "{checks} branches decided in {} functions, with {} copies, each proved equivalent",
        facts.callers.len(),
        facts.copies.len()
    );
}

fn list_call(facts: &Facts, call: &Call, depth: usize, proofs: &mut std::slice::Iter<String>) {
    let copy = &facts.copies[call.copy as usize - 1];
    let indent = "  ".repeat(depth);
    println!("{indent}{}: calls {}", call.source, copy.name);
    for never in &copy.never {
        let proof = proofs.next().map_or("missing", String::as_str);
        println!("{indent}  {}: never {} (proof {proof})", never.source, never.value);
    }
    copy.calls.iter().for_each(|c| list_call(facts, c, depth + 1, proofs));
}

#[derive(Args)]
pub struct Report {
    /// The facts file that the build used
    #[arg(long)]
    facts: PathBuf,
    /// The directory given to the build with `-stemma-report`
    reports: PathBuf,
}

impl Report {
    pub fn run(self) -> Result {
        let bytes = files::bytes(&self.facts)?;
        let facts = file::read(&bytes)?;
        let hash = stemma_core::hash_of(&bytes);
        let hash: String = hash.iter().map(|b| format!("{b:02x}")).collect();
        let mut paths: Vec<PathBuf> =
            std::fs::read_dir(&self.reports)?.map(|e| Ok(e?.path())).collect::<Result<_>>()?;
        paths.retain(|p| p.extension().is_some_and(|e| e == "json"));
        paths.sort();
        if paths.is_empty() {
            return Err(format!("{}: no reports", self.reports.display()).into());
        }
        let mut applied: BTreeMap<usize, usize> = BTreeMap::new();
        let mut skipped: BTreeMap<String, String> = BTreeMap::new();
        let mut audit = false;
        for path in &paths {
            let (used, callers, more) =
                read_report(path).map_err(|e| format!("{}: {e}", path.display()))?;
            if used.0 != hash {
                return Err(format!("{}: made with other facts", path.display()).into());
            }
            audit |= used.1;
            for n in callers {
                if n >= facts.callers.len() {
                    return Err(format!("{}: names an unknown caller", path.display()).into());
                }
                *applied.entry(n).or_default() += 1;
            }
            skipped.extend(more);
        }
        let callers: Vec<Caller> = applied.keys().map(|n| facts.callers[*n].clone()).collect();
        list(&only(facts, callers));
        for (function, reason) in &skipped {
            println!("keeps its checks: {function}: {reason}");
        }
        if audit {
            println!("this is an audit build: every check is still there, and traps");
        }
        println!("{} files", paths.len());
        Ok(true)
    }
}

type OneReport = ((String, bool), Vec<usize>, Vec<(String, String)>);

fn read_report(path: &Path) -> std::result::Result<OneReport, String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let all = Json::parse(&text)?;
    let missing = || "this is not a report".to_string();
    let string = |j: &Json, key: &str| j.get(key).and_then(Json::str).map(String::from);
    let list = |key: &str| all.get(key).and_then(Json::array).ok_or_else(missing);
    let callers = list("callers")?.iter().map(|n| n.str()?.parse().ok());
    let callers = callers.collect::<Option<Vec<usize>>>().ok_or_else(missing)?;
    let skipped =
        list("skipped")?.iter().map(|s| Some((string(s, "function")?, string(s, "reason")?)));
    let skipped = skipped.collect::<Option<Vec<_>>>().ok_or_else(missing)?;
    let audit = matches!(all.get("audit"), Some(Json::Bool(true)));
    Ok(((string(&all, "facts").ok_or_else(missing)?, audit), callers, skipped))
}
