//! What is known about a project, in words. Nothing counts as proved unless
//! everything beneath it does.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use serde_json::{Value as Json, json};
use stemma_core::ast::{Package, Program, Referred, Symbol, SymbolKind};
use stemma_engine::places;
use stemma_spec::checked::{Contract, Outcome, Rule};
use stemma_spec::syntax::{Item, Met, Requirement};
use stemma_store::items::Formal;
use stemma_store::proofs::{Approvals, Job, Proof, Status, Stored};
use stemma_store::{Hash, hex};
use uuid::Uuid;

use crate::project::{Project, Task, Unit};

/// From worst to best.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Verdict {
    /// The contract contradicts itself, or does not fit the code.
    Faulty,
    Refuted,
    /// A requirement names a function without a contract.
    Missing,
    Unknown,
    Unsupported,
    /// The code does not do it, and the chapter says why.
    Unmet,
    /// Nobody has asked yet.
    Unchecked,
    /// In the queue.
    Waiting,
    /// Proved, but only as far as something else holds that is not proved.
    Open,
    Assumed,
    Proved,
}

impl Verdict {
    pub fn name(self) -> &'static str {
        match self {
            Verdict::Faulty => "faulty",
            Verdict::Refuted => "refuted",
            Verdict::Missing => "missing",
            Verdict::Unknown => "unknown",
            Verdict::Unsupported => "unsupported",
            Verdict::Unmet => "unmet",
            Verdict::Unchecked => "unchecked",
            Verdict::Waiting => "waiting",
            Verdict::Open => "open",
            Verdict::Assumed => "assumed",
            Verdict::Proved => "proved",
        }
    }
}

pub struct Answers {
    pub proofs: HashMap<Hash, Proof>,
    pub queued: HashSet<Hash>,
}

/// Where something stands in the source code.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Spot {
    pub repo: String,
    pub revision: String,
    pub file: String,
    /// The first and the last line.
    pub lines: (u32, u32),
}

/// A piece of code that an item is about.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Code {
    pub signature: String,
    pub place: String,
    pub spot: Option<Spot>,
}

/// A function of the code.
pub struct Function {
    pub repo: String,
    pub name: String,
    pub instance: String,
    pub code: Code,
    pub contract: Option<Uuid>,
    pub verdict: Verdict,
    pub lines: Vec<String>,
    pub trusted: BTreeSet<String>,
}

/// What is known about a contract, over all functions it is about.
pub struct ItemReport {
    pub verdict: Verdict,
    pub lines: Vec<String>,
    /// Everything that is taken on trust beneath it, all the way down.
    pub trusted: BTreeSet<String>,
    /// The functions.
    pub code: Vec<Code>,
    /// From the examination of the contract: its samples.
    pub samples: Json,
    /// The names of its parameters.
    pub params: Vec<String>,
}

pub struct Report {
    pub functions: Vec<Function>,
    pub contracts: BTreeMap<Uuid, ItemReport>,
    pub warnings: Vec<String>,
}

struct View<'a> {
    project: &'a Project,
    unit: &'a Unit,
    answers: &'a Answers,
}

impl Report {
    pub fn new(project: &Project, answers: &Answers) -> Report {
        let mut report = Report { functions: vec![], contracts: BTreeMap::new(), warnings: vec![] };
        if project.code.is_empty() {
            report.warnings.push("The newest commit names no code, so nothing is proved.".into());
        }
        for (repo, revision) in &project.code {
            if !project.units.iter().any(|u| u.stored.repo == *repo) {
                let message = format!("There is no package for {repo} at {revision}.");
                report.warnings.push(message);
            }
        }
        for unit in &project.units {
            View { project, unit, answers }.add_to(&mut report);
        }
        for (item, message) in &project.problems {
            let entry = report.contracts.entry(*item).or_insert_with(empty);
            entry.verdict = Verdict::Faulty;
            entry.lines = vec![message.clone()];
        }
        for f in &project.formals {
            // These are not about code, only what is about code uses them.
            if !matches!(f.item, Item::Define(_) | Item::Type(_) | Item::Requirement(_)) {
                report.contracts.entry(f.id).or_insert_with(|| ItemReport {
                    verdict: Verdict::Unchecked,
                    lines: vec!["There is no code to check it against.".into()],
                    ..empty()
                });
            }
        }
        for f in &project.formals {
            if let Item::Requirement(r) = &f.item {
                let known = report.requirement(project, r);
                report.contracts.insert(f.id, known);
            }
        }
        report
    }

    /// A requirement is met as far as the contracts are kept that it names.
    fn requirement(&self, project: &Project, r: &Requirement) -> ItemReport {
        let mut entry = empty();
        let names = match &r.met {
            Met::By(names) => names,
            Met::Not(reason) => {
                entry.verdict = Verdict::Unmet;
                entry.lines.push(format!("not met because {reason}"));
                return entry;
            }
        };
        for name in names {
            let about = |f: &&Formal| matches!(&f.item, Item::Contract(c) if c.function == *name);
            let mut contracts = project.formals.iter().filter(about).peekable();
            if contracts.peek().is_none() {
                entry.verdict = entry.verdict.min(Verdict::Missing);
                entry.lines.push(format!("{name} has no contract"));
            }
            for known in contracts.filter_map(|f| self.contracts.get(&f.id)) {
                entry.verdict = entry.verdict.min(known.verdict);
                if known.verdict != Verdict::Proved {
                    let how = match known.verdict {
                        Verdict::Open => "rests on something that is not proved".into(),
                        other => format!("is {}", other.name()),
                    };
                    entry.lines.push(format!("the contract of {name} {how}"));
                }
                entry.trusted.extend(known.trusted.iter().cloned());
                entry.code.extend(known.code.iter().cloned());
            }
        }
        entry.lines.extend(entry.trusted.iter().map(|t| format!("takes on trust: {t}")));
        entry
    }

    pub fn json(&self, project: &Project, approvals: &Approvals) -> Json {
        let functions = self.functions.iter().map(|f| {
            json!({
                "repo": f.repo, "name": f.name, "instance": f.instance, "place": f.code.place,
                "contract": f.contract.map(|c| c.to_string()),
                "verdict": f.verdict.name(), "lines": f.lines,
            })
        });
        let items = project.formals.iter().map(|f| {
            let known = self.contracts.get(&f.id);
            let own: Vec<Json> = approvals
                .current
                .iter()
                .filter(|a| a.item == f.id)
                .map(|a| json!({ "by": a.by, "at": a.at, "own": a.own }))
                .collect();
            json!({
                "item": f.id.to_string(),
                "kind": project.head.state[&f.id].body.kind(),
                "text": text_of(project, f.id),
                "uses": project.closures[&f.id].definitions.iter().map(Uuid::to_string)
                    .collect::<Vec<_>>(),
                "name": match &f.item {
                    Item::Loop(l) => format!("loop {} of {}", l.number, l.function),
                    other => other.name().to_string(),
                },
                "place": place_of(f),
                "closure": hex(&project.closures[&f.id].hash),
                "verdict": known.map(|k| k.verdict.name()),
                "lines": known.map(|k| &k.lines),
                "trusted": known.map(|k| &k.trusted),
                "approvals": own,
                "lapsed": approvals.lapsed.contains(&f.id),
                "reworded": approvals.reworded.contains(&f.id),
            })
        });
        json!({
            "commit": hex(&project.head.commit),
            "code": project.code,
            "warnings": self.warnings,
            "functions": functions.collect::<Vec<_>>(),
            "items": items.collect::<Vec<_>>(),
        })
    }
}

pub fn code_of(stored: &Stored, symbol: &Symbol) -> Code {
    let at = &symbol.location;
    Code {
        signature: symbol.signature.clone(),
        place: format!("{}:{}", at.file, at.begin.line),
        spot: Some(Spot {
            repo: stored.repo.clone(),
            revision: stored.revision.clone(),
            file: at.file.clone(),
            lines: (at.begin.line, at.end.line),
        }),
    }
}

fn text_of(project: &Project, item: Uuid) -> &str {
    project.head.state[&item].body.formal().unwrap_or("")
}

fn empty() -> ItemReport {
    ItemReport {
        verdict: Verdict::Proved,
        lines: vec![],
        trusted: BTreeSet::new(),
        code: vec![],
        samples: Json::Null,
        params: vec![],
    }
}

fn place_of(f: &Formal) -> String {
    format!("{}:{}", f.chapter, f.at.line)
}

fn located(package: &Package, source: u32) -> String {
    match package.source_map.get((source as usize).wrapping_sub(1)) {
        Some(entry) => format!("{}:{}", entry.location.file, entry.location.begin.line),
        None => "an unknown place".into(),
    }
}

impl View<'_> {
    fn add_to(&self, report: &mut Report) {
        let package = self.unit.package();
        // What each question alone says, and what else has to hold for it.
        let mut own: Vec<(Verdict, Vec<String>, Vec<String>)> = vec![];
        for (program, task) in package.programs.iter().zip(&self.unit.programs) {
            own.push(match task {
                Task::Assumed => (Verdict::Assumed, vec![], vec![]),
                Task::Gap(reason) => (Verdict::Unsupported, vec![reason.clone()], vec![]),
                Task::Prove(job) => match self.answers.proofs.get(&job.key) {
                    None => (self.missing(job), vec![], vec![]),
                    Some(proof) => {
                        let relies = strings(&proof.detail["relies_on"]);
                        (verdict(proof.status), self.describe(program, &proof.detail), relies)
                    }
                },
            });
        }
        let mut examined: HashMap<&str, (Verdict, Vec<String>, Json)> = HashMap::new();
        for ((_, contract), job) in self.unit.set.contracts.iter().zip(&self.unit.contracts) {
            let result = match self.answers.proofs.get(&job.key) {
                None => (self.missing(job), vec![], Json::Null),
                Some(proof) => {
                    let verdict = match proof.status {
                        Status::Refuted => Verdict::Faulty,
                        other => verdict(other),
                    };
                    let lines = faults(contract, &proof.detail, self.chapter(contract));
                    (verdict, lines, proof.detail["samples"].clone())
                }
            };
            examined.insert(&contract.instance, result);
        }
        let open = self.open(&own, &examined);

        let first = report.functions.len();
        for (program, (verdict, lines, relies)) in package.programs.iter().zip(&own) {
            let (mut verdict, mut lines) = (*verdict, lines.clone());
            for callee in relies.iter().filter(|c| open.contains(c.as_str())) {
                verdict = verdict.min(Verdict::Open);
                lines.push(format!("counts only if {callee} keeps its contract"));
            }
            if verdict == Verdict::Proved && open.contains(program.instance.as_str()) {
                verdict = Verdict::Open;
                lines.push("counts only if its own contract makes sense".into());
            }
            let trusted = self.trusted(&program.instance, &own);
            lines.extend(trusted.iter().map(|t| format!("takes on trust: {t}")));
            let (name, code) = self.symbol(&program.symbol, &program.instance);
            report.functions.push(Function {
                repo: self.unit.stored.repo.clone(),
                name,
                instance: program.instance.clone(),
                code,
                contract: self.unit.item(&program.instance),
                verdict,
                lines,
                trusted,
            });
        }
        // A function can have several reasons for not being translated.
        let mut gaps: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for gap in package.gaps.iter().filter(|g| g.instance.is_none()) {
            let reason = format!("{}: {}", gap.reason, gap.explanation);
            gaps.entry(&gap.symbol).or_default().push(reason);
        }
        for (symbol, lines) in gaps {
            let (name, code) = self.symbol(symbol, symbol);
            report.functions.push(Function {
                repo: self.unit.stored.repo.clone(),
                name,
                instance: symbol.into(),
                code,
                contract: None,
                verdict: Verdict::Unsupported,
                lines,
                trusted: BTreeSet::new(),
            });
        }

        for (item, contract) in &self.unit.set.contracts {
            let instance = contract.instance.as_str();
            let (verdict, lines, samples) = &examined[instance];
            let entry = report.contracts.entry(*item).or_insert_with(empty);
            let mut verdict = *verdict;
            entry.lines.extend(lines.clone());
            let about = report.functions[first..].iter().take(own.len());
            let mut about = about.filter(|f| f.instance == instance).peekable();
            if about.peek().is_none() {
                // Only declared here, so there is no code to look at.
                let symbol = package.declarations.iter().find(|d| d.instance == instance);
                let id = symbol.map_or(instance, |d| &d.symbol);
                entry.code.push(self.symbol(id, instance).1);
                if contract.assumed.is_some() {
                    verdict = verdict.min(Verdict::Assumed);
                } else {
                    verdict = verdict.min(Verdict::Unsupported);
                    entry
                        .lines
                        .push(format!("{}: the function has no code here", contract.function));
                }
            }
            for f in about {
                verdict = verdict.min(f.verdict);
                entry.lines.extend(f.lines.clone());
                entry.trusted.extend(f.trusted.iter().cloned());
                entry.code.push(f.code.clone());
            }
            if let Some(reason) = &contract.assumed {
                entry.trusted.insert(format!("{}, because {reason}", contract.function));
                entry.lines.push(format!("nothing is proved; it is assumed because: {reason}"));
            }
            if !contract.types().is_empty() {
                let types: Vec<_> = contract.types().into_iter().collect();
                entry.lines.push(format!("uses what always holds for {}", types.join(", ")));
            }
            for case in contract.cases.iter().filter(|c| c.outcome == Outcome::Unspecified) {
                let chapter = self.chapter(contract);
                entry.lines.push(format!("left open on purpose: {chapter}:{}", case.at.line));
            }
            entry.verdict = entry.verdict.min(verdict);
            entry.samples = samples.clone();
            entry.params = shown_params(contract).map(String::from).collect();
            entry.lines.dedup();
            entry.code.dedup();
        }
        // A claim about a loop is a part of the proof of its function.
        for (item, l) in &self.unit.set.loops {
            let entry = report.contracts.entry(*item).or_insert_with(empty);
            let functions = report.functions[first..].iter().take(own.len());
            for f in functions.filter(|f| f.instance == l.instance) {
                entry.verdict = entry.verdict.min(f.verdict);
                entry.lines.extend(f.lines.clone());
                entry.code.push(f.code.clone());
            }
            entry.lines.dedup();
            entry.code.dedup();
        }
        for (item, _, function) in &self.unit.set.untranslated {
            let entry = report.contracts.entry(*item).or_insert_with(empty);
            entry.verdict = entry.verdict.min(Verdict::Unsupported);
            entry.lines.push(format!("{function} is not translated, so nothing is proved"));
        }
    }

    fn missing(&self, job: &Job) -> Verdict {
        match self.answers.queued.contains(&job.key) {
            true => Verdict::Waiting,
            false => Verdict::Unchecked,
        }
    }

    fn chapter(&self, contract: &Contract) -> &str {
        let item = self.unit.item(&contract.instance);
        item.and_then(|i| self.project.formal(i)).map_or("?", |f| &f.chapter)
    }

    /// The functions whose contracts cannot be relied on.
    fn open(
        &self,
        own: &[(Verdict, Vec<String>, Vec<String>)],
        examined: &HashMap<&str, (Verdict, Vec<String>, Json)>,
    ) -> HashSet<&str> {
        let programs = &self.unit.package().programs;
        let done = |v: Verdict| matches!(v, Verdict::Proved | Verdict::Assumed);
        let mut open: HashSet<&str> = HashSet::new();
        for (_, c) in &self.unit.set.contracts {
            let translated = programs.iter().any(|p| p.instance == c.instance);
            let fine = examined[c.instance.as_str()].0 == Verdict::Proved;
            if !fine || (!translated && c.assumed.is_none()) {
                open.insert(&c.instance);
            }
        }
        for (p, (verdict, _, _)) in programs.iter().zip(own) {
            if !done(*verdict) {
                open.insert(&p.instance);
            }
        }
        loop {
            let more: Vec<&str> = programs
                .iter()
                .zip(own)
                .filter(|(p, _)| !open.contains(p.instance.as_str()))
                .filter(|(_, (_, _, relies))| relies.iter().any(|c| open.contains(c.as_str())))
                .map(|(p, _)| p.instance.as_str())
                .collect();
            if more.is_empty() {
                return open;
            }
            open.extend(more);
        }
    }

    /// What the proof of a function rests on without a proof, all the way down:
    /// assumed contracts, and what the code itself says to assume.
    fn trusted(
        &self,
        instance: &str,
        own: &[(Verdict, Vec<String>, Vec<String>)],
    ) -> BTreeSet<String> {
        let package = self.unit.package();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut waiting = vec![instance];
        let mut found = BTreeSet::new();
        while let Some(name) = waiting.pop() {
            if !seen.insert(name) {
                continue;
            }
            let contract = self.unit.set.contracts.iter().find(|(_, c)| c.instance == name);
            if let Some((_, c)) = contract
                && let Some(reason) = &c.assumed
                && name != instance
            {
                found.insert(format!("{}, because {reason}", c.function));
            }
            for (i, p) in package.programs.iter().enumerate().filter(|(_, p)| p.instance == name) {
                waiting.extend(own[i].2.iter().map(String::as_str));
                let Task::Prove(job) = &self.unit.programs[i] else { continue };
                let Some(proof) = self.answers.proofs.get(&job.key) else { continue };
                for one in proof.detail["assumptions"].as_array().into_iter().flatten() {
                    let at = one[1][0].as_str().zip(one[1][1].as_u64());
                    let at = at.and_then(|(i, n)| places::source(package, p.view, i, n as usize));
                    let at = at.map_or("an unknown place".into(), |s| located(package, s));
                    found.insert(format!("{} at {at}", one[0].as_str().unwrap_or("?")));
                }
            }
        }
        found
    }

    /// Name and code of a function.
    fn symbol(&self, id: &str, instance: &str) -> (String, Code) {
        let mut all = self.unit.package().symbols.iter();
        match all.find(|s| s.id == id && s.kind == SymbolKind::Function) {
            Some(s) => (s.name.clone(), code_of(&self.unit.stored, s)),
            None => {
                let place = "an unknown place".into();
                (instance.into(), Code { signature: instance.into(), place, spot: None })
            }
        }
    }

    /// The details of an answer, in terms of the code as it is now.
    fn describe(&self, program: &Program, detail: &Json) -> Vec<String> {
        let package = self.unit.package();
        let contracts = self.unit.contracts();
        let mut lines = vec![];
        let place = |at: &Json| {
            let instance = at[0].as_str()?;
            let position = at[1].as_u64()? as usize;
            let source = places::source(package, program.view, instance, position)?;
            Some(located(package, source))
        };
        let spec = |instance: &str, line: &dyn Fn(&Contract) -> Option<u32>| {
            let contract = contracts.get(instance)?;
            Some(format!("{}:{}", self.chapter(contract), line(contract)?))
        };
        let rule = |rule: Option<&Rule>| {
            let (item, at) = self.unit.set.place(rule?)?;
            let chapter = &self.project.formal(*item)?.chapter;
            Some(format!("{chapter}:{}", at.line))
        };
        if detail["for_valid"] == true {
            lines.push("has no contract, so this is about all valid arguments".into());
        }
        if let Some(reason) = detail["reason"].as_str() {
            let at = place(&detail["at"]).map(|p| p + ": ").unwrap_or_default();
            lines.push(format!("{at}{reason}"));
        }
        for f in detail["findings"].as_array().into_iter().flatten() {
            let what = &f["what"];
            let mut at = place(&f["at"]).unwrap_or_else(|| "?".into());
            let text = if let Some(id) = what["check"].as_str() {
                let check = package.checks.iter().find(|c| c.id == id);
                format!("{} ({id})", check.map_or("", |c| &c.description))
            } else if let Some(kind) = what["raises"].as_str() {
                format!("only what the contract allows is raised ({kind})")
            } else if let Some(callee) = what["requires"].as_str() {
                let n = what["condition"].as_u64().unwrap_or(0) as usize;
                let there = spec(callee, &|c| Some(c.requires.get(n)?.0.line));
                format!("the call meets what {} requires", there.as_deref().unwrap_or(callee))
            } else if let Some(callee) = what["object"].as_str() {
                let n = what["param"].as_u64().unwrap_or(0) as usize;
                let name = contracts.get(callee).and_then(|c| c.params.get(n));
                let name = name.map_or("?", |p| &p.name);
                format!("the call gives {callee} an object for {name} that is there and has values")
            } else if let Some(callee) = what["rule"].as_str() {
                let n = what["number"].as_u64().unwrap_or(0) as usize;
                let there = rule(contracts.get(callee).and_then(|c| c.given.get(n)));
                let there = there.as_deref().unwrap_or("its type");
                format!("what the call gives {callee} keeps the rule in {there}")
            } else if let Some(n) = what["kept"].as_u64() {
                let own = contracts.about(&program.instance);
                let own = own.and_then(|c| c.kept.get(n as usize));
                let about = own.map_or("the result", |r| &r.about);
                let text = format!("{about} keeps the rule of its type");
                at = rule(own).unwrap_or(at);
                text
            } else if let Some(ty) = what["step"].as_str() {
                format!("the atomic operation changes {ty} only as its type allows this task")
            } else if let Some(ty) = what["stays"].as_str() {
                let n = what["number"].as_u64().unwrap_or(0) as usize;
                let there = rule(contracts.objects.get(ty).and_then(|rules| rules.get(n)));
                let there = there.as_deref().unwrap_or("its type");
                let ty = what["called"].as_str().unwrap_or(ty);
                format!("after the atomic operation, {ty} keeps the rule in {there}")
            } else if let Some(ty) = what["race"].as_str() {
                format!("no other task can use these bytes of {ty} at the same time")
            } else if let Some(ty) = what["held"].as_str() {
                format!("the ring of {ty} keeps all bytes that were at their places in it")
            } else if what["changes"] == true {
                "only what the contract names is changed, and all of it has values".into()
            } else if let (Some(instance), Some(id)) =
                (what["loop"][0].as_str(), what["loop"][1].as_str())
            {
                let n = what["claim"].as_u64().unwrap_or(0) as usize;
                let mut loops = self.unit.set.loops.iter();
                if let Some((item, l)) = loops.find(|(_, l)| l.instance == instance && l.id == id)
                    && let Some((claim, _)) = l.keeps.get(n)
                {
                    let chapter = self.project.formal(*item).map_or("?", |f| &f.chapter);
                    at = format!("{chapter}:{}", claim.line);
                }
                let first = what["first"] == true;
                let when = if first { "when the loop begins" } else { "each time around" };
                format!("the claim about the loop holds {when}")
            } else {
                let n = what["case"].as_u64().unwrap_or(0) as usize;
                let case = spec(&program.instance, &|c| Some(c.cases.get(n)?.at.line));
                at = case.unwrap_or(at);
                "the function does what this case says".into()
            };
            lines.push(match f["reason"].as_str() {
                Some(reason) => format!("{at}: could not be decided ({reason}): {text}"),
                None => {
                    let names = program.params.iter();
                    let names = names.map(|p| p.source_name.as_ref().unwrap_or(&p.name).as_str());
                    let mut all = named(names, &f["inputs"]);
                    for choice in f["choices"].as_array().into_iter().flatten() {
                        let part = |i: usize| choice[i].as_str().unwrap_or("?");
                        all.push(format!("{} = {}", part(0), part(1)));
                    }
                    let run = if all.is_empty() { "every run".into() } else { all.join(", ") };
                    let end = f["end"].as_str().unwrap_or("?");
                    format!("{at}: false for {run}: {text}, but it {end}")
                }
            });
        }
        lines
    }
}

fn verdict(status: Status) -> Verdict {
    match status {
        Status::Proved => Verdict::Proved,
        Status::Refuted => Verdict::Refuted,
        Status::Unknown => Verdict::Unknown,
        Status::Unsupported => Verdict::Unsupported,
    }
}

/// Inputs with the names of their parameters. The place for a result has none.
fn named<'a>(names: impl Iterator<Item = &'a str>, values: &Json) -> Vec<String> {
    let values = values.as_array().into_iter().flatten();
    names.zip(values).filter_map(|(n, v)| Some(format!("{n} = {}", v.as_str()?))).collect()
}

/// The parameters that a caller sees.
fn shown_params(contract: &Contract) -> impl Iterator<Item = &str> {
    let result = |r: &stemma_core::ast::Refers| r.what == Referred::Result;
    let seen = contract.params.iter().filter(move |p| !p.refers.as_ref().is_some_and(result));
    seen.map(|p| p.name.as_str())
}

fn strings(value: &Json) -> Vec<String> {
    value.as_array().into_iter().flatten().filter_map(|v| v.as_str().map(String::from)).collect()
}

/// What is wrong with a contract itself.
fn faults(contract: &Contract, detail: &Json, chapter: &str) -> Vec<String> {
    let mut lines = vec![];
    if let Some(reason) = detail["reason"].as_str() {
        lines.push(format!("the contract could not be examined: {reason}"));
    }
    for problem in detail["problems"].as_array().into_iter().flatten() {
        let cases = problem["cases"].as_array().into_iter().flatten();
        let cases: Vec<String> = cases
            .filter_map(|i| contract.cases.get(i.as_u64()? as usize))
            .map(|c| format!("{chapter}:{}", c.at.line))
            .collect();
        let cases = cases.join(" and ");
        let mut line = match problem["what"].as_str().unwrap_or("") {
            "not exhaustive" => "no case says what happens".to_string(),
            "overlap" => format!("two cases apply at once: {cases}"),
            "unreachable" => format!("remark: this case never applies: {cases}"),
            "impossible" => "no caller can meet what it requires".into(),
            "trivial" => "remark: any implementation would satisfy it".into(),
            _ => format!("could not be decided: {}", problem["reason"].as_str().unwrap_or("?")),
        };
        let named = named(contract.params.iter().map(|p| p.name.as_str()), &problem["example"]);
        if !named.is_empty() {
            line += &format!(" (for {})", named.join(", "));
        }
        lines.push(line);
    }
    lines
}
