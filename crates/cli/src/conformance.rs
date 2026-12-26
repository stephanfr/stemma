//! `stemma conformance`: the suite that every adapter must pass before its
//! proofs count. It is the same for all languages. See
//! `tests/conformance/README.md` for the rules and the file that lists the
//! cases.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::Stdio;

use clap::Args;
use num_bigint::BigUint;
use stemma_core::ast::{Package, Program, Referred, Refers, Type};
use stemma_engine::interpret::{End, Interpreter};
use stemma_engine::value::{Base, Pointer, Value};
use stemma_engine::{Contracts, Options, Outcome, Report, Verdict, What};
use stemma_spec::set::Set;

use crate::check::{check_all, find, in_parallel, inputs, symbol_name};
use crate::json::Json;
use crate::replay::{describe, plain, replay};
use crate::{Result, files, ingest};

#[derive(Args)]
pub struct Conformance {
    #[arg(long)]
    adapter: String,
    /// The configuration of the project with the cases
    #[arg(long)]
    config: PathBuf,
    /// The file that lists the cases
    #[arg(long)]
    cases: PathBuf,
    /// A directory for the files that the suite writes
    #[arg(long)]
    work: PathBuf,
    /// Random inputs for the comparison of Core with the compiled code, over
    /// all functions together
    #[arg(long, default_value_t = 1_000_000)]
    inputs: usize,
    /// Where the random inputs start
    #[arg(long, default_value_t = 1)]
    seed: u64,
    #[arg(long)]
    cross_check: bool,
}

/// What a function has to show.
enum Case {
    /// Refuted by this check.
    Broken(String),
    Proved,
    /// Reported with this gap, or, without one, by the engine.
    Unsupported(Option<String>),
    /// Neither proved nor refuted.
    Unknown,
}

struct Description {
    /// Each check, and whether the compiled code traps when it fails.
    checks: HashMap<String, bool>,
    gaps: HashSet<String>,
}

impl Conformance {
    pub fn run(self) -> Result {
        std::fs::create_dir_all(&self.work)?;
        let description = self.description()?;
        let mut problems = vec![];

        let (first, again) = (self.work.join("package.corepkg"), self.work.join("again.corepkg"));
        for out in [&first, &again] {
            ingest::run_adapter(&self.adapter, &self.config, out, None)?;
        }
        // Reading it checks that it is valid and that every statement has a
        // source location.
        let (package, bytes) = files::package(&first)?;
        if bytes != files::bytes(&again)? {
            problems.push("the same input gave two different packages".to_string());
        }
        for check in &package.checks {
            if !description.checks.contains_key(&check.id) {
                problems.push(format!("the package has the undeclared check {}", check.id));
            }
        }
        for gap in &package.gaps {
            if !description.gaps.contains(&gap.reason) {
                problems.push(format!("the package has the undeclared gap {}", gap.reason));
            }
        }

        let cases = self.cases(&description, &mut problems)?;
        let programs: Vec<&Program> = package.programs.iter().collect();
        let options = Options { cross_check: self.cross_check, ..Options::default() };
        // Without a contract, functions are checked for valid arguments.
        let set = Set::<()>::new(&[], &package).map_err(|(_, e)| e.to_string())?;
        let reports = check_all(&package, &programs, &Contracts::of(&set), &options);
        let mut refuted = vec![];
        for (function, case) in &cases {
            match verdict(&package, &reports, function, case) {
                Ok(found) => refuted.extend(found.map(|report| (report, case))),
                Err(problem) => problems.push(format!("{function}: {problem}")),
            }
        }
        println!("{} cases: {} problems", cases.len(), problems.len());

        let before = problems.len();
        let results = in_parallel(&refuted, |(report, case)| {
            self.replays(&package, &description, report, case).map_err(|e| e.to_string())
        });
        for ((report, _), result) in refuted.iter().zip(results) {
            match result {
                Ok(found) => problems.extend(found),
                Err(problem) => problems.push(format!("{}: {problem}", report.instance)),
            }
        }
        println!(
            "{} counterexamples replayed: {} problems",
            refuted.len(),
            problems.len() - before
        );

        let before = problems.len();
        let (functions, compared) = self.compare(&package, &description, &mut problems);
        println!(
            "{compared} random inputs for {functions} functions, compared with the compiled code: \
             {} problems",
            problems.len() - before
        );
        for problem in &problems {
            println!("PROBLEM {problem}");
        }
        Ok(problems.is_empty())
    }

    fn description(&self) -> Result<Description> {
        let json = describe(&self.adapter)?;
        let list = |key: &str| {
            let found = json.get(key).and_then(Json::array);
            found.ok_or_else(|| format!("describe: there is no list of {key}"))
        };
        let text = |entry: &Json, key: &str| {
            let found = entry.get(key).and_then(Json::str).map(str::to_string);
            found.ok_or_else(|| format!("describe: an entry has no {key}"))
        };
        let checks = list("checks")?.iter().map(|c| {
            let Some(Json::Bool(traps)) = c.get("traps") else {
                return Err("describe: a check does not say whether it traps".to_string());
            };
            Ok((text(c, "id")?, *traps))
        });
        let gaps = list("gaps")?.iter().map(|g| text(g, "reason"));
        Ok(Description {
            checks: checks.collect::<std::result::Result<_, _>>()?,
            gaps: gaps.collect::<std::result::Result<_, _>>()?,
        })
    }

    /// Reads the cases. Everything the adapter declares needs one.
    fn cases(&self, d: &Description, problems: &mut Vec<String>) -> Result<Vec<(String, Case)>> {
        let text = String::from_utf8(files::bytes(&self.cases)?)?;
        let mut cases = vec![];
        let (mut checks, mut gaps) = (HashSet::new(), HashSet::new());
        for (i, line) in text.lines().enumerate() {
            let words: Vec<&str> =
                line.split('#').next().unwrap_or("").split_whitespace().collect();
            match words[..] {
                [] => {}
                ["check", id, broken, fixed] => {
                    checks.insert(id.to_string());
                    cases.push((broken.into(), Case::Broken(id.into())));
                    cases.push((fixed.into(), Case::Proved));
                }
                ["gap", reason, function] => {
                    gaps.insert(reason.to_string());
                    cases.push((function.into(), Case::Unsupported(Some(reason.into()))));
                }
                ["unsupported", function] => cases.push((function.into(), Case::Unsupported(None))),
                ["unknown", function] => cases.push((function.into(), Case::Unknown)),
                _ => {
                    let place = format!("{}:{}", self.cases.display(), i + 1);
                    return Err(format!("{place}: this is not a case").into());
                }
            }
        }
        let declared: HashSet<_> = d.checks.keys().cloned().collect();
        for (what, declared, shown) in [("check", &declared, &checks), ("gap", &d.gaps, &gaps)] {
            for id in declared.difference(shown) {
                problems.push(format!("the {what} {id} has no case"));
            }
            for id in shown.difference(declared) {
                problems.push(format!("there are cases for {id}, which is not a declared {what}"));
            }
        }
        Ok(cases)
    }

    /// Runs the compiled code on a counterexample, and has a test written.
    fn replays(
        &self,
        package: &Package,
        d: &Description,
        report: &Report,
        case: &Case,
    ) -> Result<Vec<String>> {
        let Case::Broken(wanted) = case else { return Ok(vec![]) };
        let mut problems = vec![];
        for finding in &report.findings {
            let (Outcome::Refuted(c), What::Check(check)) = (&finding.outcome, &finding.what)
            else {
                continue;
            };
            let values: Vec<Value> = c.inputs.iter().map(|(_, v)| v.clone()).collect();
            let name = format!("{}, {}", report.instance, inputs(package, c));
            if d.checks[check] {
                let result = self.execute(&report.instance, std::slice::from_ref(&values))?;
                if !result[0].trapped.contains(check) {
                    problems.push(format!("{name}: the compiled code does not fail {check}"));
                }
            }
            if check == wanted {
                let file: String =
                    report.instance.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
                let out = self.work.join(format!("{file}.{}", finding.source));
                if let Err(reason) =
                    replay(&self.adapter, &self.config, &out, &report.instance, check, &values)?
                {
                    problems.push(format!("{name}: there is no test: {reason}"));
                }
            }
        }
        Ok(problems)
    }

    /// Runs functions on random inputs, as Core and as compiled code.
    fn compare(
        &self,
        package: &Package,
        d: &Description,
        problems: &mut Vec<String>,
    ) -> (usize, usize) {
        // Functions that call something without a program cannot be run as Core.
        let runs = |p: &&Program| {
            // The harness cannot take a result that is written to memory.
            let result = |r: &Refers| r.what == Referred::Result;
            if p.params.iter().any(|p| p.refers.as_ref().is_some_and(result)) {
                return false;
            }
            let types = p.params.iter().map(|p| &p.ty);
            let Some(zeros) = types.map(|t| zero(package, t)).collect() else { return false };
            // An address says nothing that could be compared.
            if holds_pointer(package, &p.returns) {
                return false;
            }
            !matches!(Interpreter::new(package).run(p, zeros), End::Unsupported(_))
        };
        let programs: Vec<&Program> = package.programs.iter().filter(runs).collect();
        let several = programs.iter().filter(|p| !p.params.is_empty()).count().max(1);
        let results = in_parallel(&programs, |program| {
            let mut random = Random(self.seed ^ hash(&program.instance));
            let given = program.params.iter().any(|p| holds_pointer(package, &p.ty));
            let mut count =
                if program.params.is_empty() { 1 } else { self.inputs.div_ceil(several) };
            let rows: Vec<Vec<Value>> = (0..count)
                .map(|_| program.params.iter().map(|p| random.value(package, &p.ty)).collect())
                .collect();
            let compiled = self.execute(&program.instance, &rows).map_err(|e| e.to_string())?;
            let mut interpreter = Interpreter::new(package);
            // A small type repeats its values, and a loop can take long.
            let mut known: HashMap<String, (End, Memory)> = HashMap::new();
            let mut found: BTreeMap<String, (usize, String)> = BTreeMap::new();
            for (row, result) in rows.into_iter().zip(compiled) {
                let shown = || row.iter().map(plain).collect::<Vec<_>>().join(" ");
                let (end, memory) = known.entry(format!("{row:?}")).or_insert_with(|| {
                    let end = interpreter.run(program, row.clone());
                    let mut given = vec![];
                    row.iter().for_each(|value| pointers(value, &mut given));
                    (end, given.into_iter().map(|p| interpreter.left(p)).collect())
                });
                // Only some inputs may lead to what the engine cannot do yet
                // with memory that a function is given.
                if given && matches!(end, End::Unsupported(_)) {
                    count -= 1;
                    continue;
                }
                if let Some(difference) = result.differs(end, memory, d) {
                    let entry = found.entry(difference).or_insert_with(|| (0, shown()));
                    entry.0 += 1;
                }
            }
            Ok::<_, String>((count, found))
        });
        let mut compared = 0;
        for (program, result) in programs.iter().zip(results) {
            match result {
                Ok((count, found)) => {
                    compared += count;
                    for (difference, (times, example)) in found {
                        problems.push(format!(
                            "{}: {difference}, {times} times, such as for {example}",
                            program.instance
                        ));
                    }
                }
                Err(error) => problems.push(format!("{}: {error}", program.instance)),
            }
        }
        (programs.len(), compared)
    }

    /// Runs a compiled function on each row of arguments.
    fn execute(&self, instance: &str, rows: &[Vec<Value>]) -> Result<Vec<Compiled>> {
        let mut input = String::new();
        for row in rows {
            input += &row.iter().map(plain).collect::<Vec<_>>().join(" ");
            input.push('\n');
        }
        let mut child = ingest::adapter(&self.adapter)?
            .arg("run")
            .arg("--config")
            .arg(&self.config)
            .arg("--program")
            .arg(instance)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        // Written by another thread, so that neither side waits for the other
        // with a full pipe.
        let mut stdin = child.stdin.take().expect("piped");
        let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
        let output = child.wait_with_output()?;
        // If the adapter stopped reading, its own message says why.
        let _ = writer.join();
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).trim().to_string().into());
        }
        let text = String::from_utf8(output.stdout)?;
        let results = text.lines().map(Compiled::parse).collect::<Result<Vec<_>>>()?;
        if results.len() != rows.len() {
            return Err(format!("{} results for {} inputs", results.len(), rows.len()).into());
        }
        Ok(results)
    }
}

/// How a run of the compiled code ended.
struct Compiled {
    returned: Option<String>,
    /// The checks that the trap can stand for.
    trapped: Vec<String>,
    /// What the optimized code returned, if that was something else.
    optimized: Option<String>,
    /// What each buffer then holds, and what it holds after the optimized code.
    memory: [Memory; 2],
}

/// The bytes of each buffer that a function was given, where they are known.
type Memory = Vec<Vec<Option<u8>>>;

/// The pointers in a value that lead to a buffer, in the order of the adapter.
fn pointers<'a>(value: &'a Value, all: &mut Vec<&'a Pointer>) {
    match value {
        Value::Ptr(p @ Pointer { base: Base::Given(_), .. }) => all.push(p),
        Value::Rec(_, fields) => fields.iter().for_each(|(_, value)| pointers(value, all)),
        _ => {}
    }
}

impl Compiled {
    fn parse(line: &str) -> Result<Compiled> {
        let json = Json::parse(line)?;
        let text = |key: &str| json.get(key).and_then(Json::str).map(str::to_string);
        let memory = |key: &str| -> Result<Memory> {
            let buffers = json.get(key).and_then(Json::array).unwrap_or(&[]).iter();
            let bytes = |text: &str| {
                let all = text.trim_matches(['[', ']']).split(',').filter(|b| !b.is_empty());
                all.map(|b| Ok(Some(b.parse()?))).collect()
            };
            buffers.map(|b| bytes(b.str().ok_or("run: unexpected memory")?)).collect()
        };
        let trapped = json.get("trapped").and_then(Json::array).unwrap_or(&[]);
        let result = Compiled {
            returned: text("returned"),
            trapped: trapped.iter().filter_map(Json::str).map(str::to_string).collect(),
            optimized: text("optimized"),
            memory: [memory("memory")?, memory("optimized_memory")?],
        };
        if result.returned.is_some() == result.trapped.is_empty() {
            Ok(result)
        } else {
            Err(format!("run: unexpected result {line}").into())
        }
    }

    /// How the compiled code did something else than the Core.
    fn differs(&self, core: &End, left: &Memory, d: &Description) -> Option<String> {
        // Core does not say what is in padding.
        let differ = |found: &Memory| {
            let same = |(a, b): (&Vec<Option<u8>>, &Vec<Option<u8>>)| {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.is_none() || a == b)
            };
            left.len() != found.len() || !left.iter().zip(found).all(same)
        };
        match core {
            End::Returned(value) => match (&self.returned, &self.optimized) {
                (None, _) => Some(format!("Core returns, but the code fails {:?}", self.trapped)),
                (Some(found), _) if *found != plain(value) => {
                    Some("Core and the code return different values".into())
                }
                (_, Some(_)) => Some("the optimized code does something else".into()),
                _ if differ(&self.memory[0]) => {
                    Some("Core and the code leave different values in memory".into())
                }
                _ if differ(&self.memory[1]) => {
                    Some("the optimized code leaves something else in memory".into())
                }
                _ => None,
            },
            // The code has no way to tell, and goes on with whatever it finds.
            End::Failed { check, .. } if !d.checks[check] => None,
            End::Failed { check, .. } if self.trapped.contains(check) => None,
            End::Failed { check, .. } => Some(format!("Core fails {check}, but the code does not")),
            other => Some(format!("Core ends with {other:?}")),
        }
    }
}

/// Compares one function's reports with what the case asks. Returns the report
/// if it is a refutation.
fn verdict<'a>(
    package: &Package,
    reports: &'a [Report],
    function: &str,
    case: &Case,
) -> std::result::Result<Option<&'a Report>, String> {
    let programs = find(package, function);
    let programs: Vec<_> = programs
        .into_iter()
        .filter(|p| symbol_name(package, p) == function || p.instance == function)
        .collect();
    let report = |p: &Program| reports.iter().find(|r| r.instance == p.instance).expect("checked");
    if let Case::Unsupported(Some(reason)) = case {
        let named = |id: &str| package.symbols.iter().any(|s| s.id == id && s.name == function);
        let gap = package.gaps.iter().any(|g| g.reason == *reason && named(&g.symbol));
        let passed = programs.iter().any(|p| report(p).verdict != Verdict::Unsupported);
        return match (gap, passed) {
            (true, false) => Ok(None),
            _ => Err(format!("it is not reported with the gap {reason}")),
        };
    }
    let [program] = programs[..] else {
        return Err(format!("{} programs have this name", programs.len()));
    };
    let report = report(program);
    match (case, report.verdict) {
        (Case::Broken(check), Verdict::Refuted) => {
            let hit = report.findings.iter().any(|f| {
                matches!(f.outcome, Outcome::Refuted(_)) && f.what == What::Check(check.clone())
            });
            if hit { Ok(Some(report)) } else { Err(format!("it is refuted, but not by {check}")) }
        }
        (Case::Proved, Verdict::Proved)
        | (Case::Unsupported(None), Verdict::Unsupported)
        | (Case::Unknown, Verdict::Unknown) => Ok(None),
        (_, found) => Err(format!("the verdict is {found:?}: {:?}", report.findings)),
    }
}

fn holds_pointer(package: &Package, ty: &Type) -> bool {
    match ty {
        Type::Ptr => true,
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name);
            def.is_some_and(|d| d.fields.iter().any(|f| holds_pointer(package, &f.ty)))
        }
        _ => false,
    }
}

/// A value whose parts are all made by `leaf`, or nothing if the type holds
/// something other than integers, truth values and pointers.
fn build(package: &Package, ty: &Type, leaf: &mut dyn FnMut(&Type) -> Value) -> Option<Value> {
    match ty {
        Type::Bool | Type::Bv(_) | Type::Ptr => Some(leaf(ty)),
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name)?;
            let mut fields = vec![];
            for f in &def.fields {
                fields.push((f.name.clone(), build(package, &f.ty, leaf)?));
            }
            Some(Value::Rec(name.clone(), fields))
        }
        _ => None,
    }
}

fn zero(package: &Package, ty: &Type) -> Option<Value> {
    build(package, ty, &mut |ty| match ty {
        Type::Bv(width) => Value::bv(*width, 0u8),
        Type::Ptr => Value::Ptr(Pointer::NULL),
        _ => Value::Bool(false),
    })
}

/// FNV-1a. The inputs of a function stay the same when others are added.
fn hash(text: &str) -> u64 {
    text.bytes()
        .fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3))
}

/// SplitMix64.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn value(&mut self, package: &Package, ty: &Type) -> Value {
        build(package, ty, &mut |ty| self.leaf(ty)).expect("only programs that can run")
    }

    /// Half of the numbers are near 0, near a power of two or near the largest
    /// value, where faults hide.
    fn leaf(&mut self, ty: &Type) -> Value {
        if *ty == Type::Ptr {
            let size = self.next() % 24;
            let bytes: Vec<u8> = (0..size).map(|_| self.next() as u8).collect();
            return Value::Ptr(match self.next() % 8 {
                0 => Pointer::NULL,
                _ => Pointer::to_bytes(1 + self.next() % (1 << 40), &bytes),
            });
        }
        let Type::Bv(width) = ty else { return Value::Bool(self.next() & 1 == 1) };
        let near = BigUint::from(self.next() % 5);
        // Adding the whole range and reducing later avoids negative numbers.
        let range = BigUint::from(1u8) << width;
        let around = |center: BigUint| center + &range + near - 2u8;
        let number = match self.next() % 8 {
            0 | 1 => around(BigUint::ZERO),
            2 => around(BigUint::from(1u8) << (self.next() % u64::from(*width))),
            3 => around(BigUint::from(1u8) << (width - 1)),
            _ => {
                let words = (0..width.div_ceil(32)).map(|_| self.next() as u32).collect();
                BigUint::new(words)
            }
        };
        Value::bv(*width, number)
    }
}
