//! `stemma diff`: compares what two versions of a function do.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use clap::Args;
use stemma_core::ast::{Callee, Package, Program, StatementKind};
use stemma_engine::interpret::End;
use stemma_engine::{Difference, Options, diff};

use crate::check::{display_name, find, in_parallel, inputs, place};
use crate::{Result, files};

#[derive(Args)]
pub struct Diff {
    old: PathBuf,
    new: PathBuf,
    /// Only this function. OLD=NEW compares two functions of different names
    #[arg(long, value_name = "NAME|OLD=NEW")]
    function: Option<String>,
}

impl Diff {
    pub fn run(self) -> Result {
        let ((old, _), (new, _)) = (files::package(&self.old)?, files::package(&self.new)?);
        let one = |package, name: &str| match find(package, name)[..] {
            [one] => Ok(one),
            [] => Err(format!("no translated function matches {name:?}")),
            ref several => Err(format!("{} functions match {name:?}", several.len())),
        };
        let (mut added, mut removed) = (0, 0);
        let pairs: Vec<(&Program, &Program)> = match &self.function {
            Some(names) => {
                let (a, b) = names.split_once('=').unwrap_or((names, names));
                vec![(one(&old, a)?, one(&new, b)?)]
            }
            None => {
                let known = |package: &Package, p: &Program| {
                    package.programs.iter().any(|q| q.instance == p.instance && q.view == p.view)
                };
                for (package, other, word, count) in
                    [(&old, &new, "removed", &mut removed), (&new, &old, "added", &mut added)]
                {
                    for p in package.programs.iter().filter(|p| !known(other, p)) {
                        *count += 1;
                        println!("{word:<12} {}", display_name(package, p));
                    }
                }
                let same =
                    |p: &&Program, q: &&Program| p.instance == q.instance && p.view == q.view;
                let partner = |p| new.programs.iter().find(|q| same(&p, q));
                old.programs.iter().filter_map(|p| Some((p, partner(p)?))).collect()
            }
        };

        let results = in_parallel(&pairs, |(a, b)| {
            // A callee without a program may have changed in ways not seen here.
            let (before, after) = (code(&old, a), code(&new, b));
            (before != after || before.values().any(Option::is_none))
                .then(|| diff((&old, a), (&new, b), &Options::default()))
        });
        let (mut unchanged, mut equivalent, mut differ, mut open) = (0, 0, 0, 0);
        for ((_, program), result) in pairs.iter().zip(results) {
            let name = display_name(&new, program);
            match result {
                None => unchanged += 1,
                Some(Difference::Equivalent) => {
                    equivalent += 1;
                    println!("{:<12} {name}", "equivalent");
                }
                Some(Difference::Differs { inputs: found, old: a }) => {
                    differ += 1;
                    println!("{:<12} {name}", "differs");
                    println!("    for {}", inputs(&new, &found));
                    println!("    the old one {}", ending(&old, &a));
                    println!("    the new one {}", ending(&new, &found.end));
                }
                Some(Difference::Unknown(reason)) => {
                    open += 1;
                    println!("{:<12} {name}\n    {reason}", "unknown");
                }
                Some(Difference::Unsupported(u)) => {
                    open += 1;
                    println!("{:<12} {name}\n    {}: {}", "unsupported", u.instance, u.reason);
                }
            }
        }
        println!(
            "{unchanged} unchanged, {equivalent} equivalent, {differ} differ, {open} not decided, \
             {added} added, {removed} removed"
        );
        // Functions without a program are in neither count.
        let gaps = |p: &Package| {
            p.gaps
                .iter()
                .filter(|g| g.instance.is_none())
                .map(|g| g.symbol.clone())
                .collect::<HashSet<_>>()
        };
        let untranslated = gaps(&old).union(&gaps(&new)).count();
        if self.function.is_none() && untranslated > 0 {
            println!("{untranslated} functions are not compared, since they are not translated");
        }
        Ok(differ + open + added + removed == 0 && (self.function.is_some() || untranslated == 0))
    }
}

/// The hashes of a program and all it calls, so that equal ones need no proof.
fn code(package: &Package, program: &Program) -> HashMap<String, Option<[u8; 32]>> {
    let mut found = HashMap::new();
    let mut waiting = vec![program.instance.clone()];
    while let Some(instance) = waiting.pop() {
        if found.contains_key(&instance) {
            continue;
        }
        let callee =
            package.programs.iter().find(|p| p.instance == instance && p.view == program.view);
        for block in callee.iter().flat_map(|p| &p.blocks) {
            for s in &block.statements {
                if let StatementKind::Call { callee: Callee::Direct(name), .. } = &s.kind {
                    waiting.push(name.clone());
                }
            }
        }
        found.insert(instance, callee.map(|p| stemma_core::core_hash(package, p)));
    }
    found
}

/// What a type is called in the source.
pub fn type_name<'a>(package: &'a Package, ty: &'a str) -> &'a str {
    package.types.iter().find(|d| d.name == ty).map_or(ty, |d| &d.source_name)
}

pub fn ending(package: &Package, end: &End) -> String {
    match end {
        End::Returned(value) => format!("returns {value}"),
        End::Raised { kind, payload } => format!("raises {kind} with {payload}"),
        End::Failed { check, source } => {
            format!("fails the check {check} at {}", place(package, *source))
        }
        End::Unmet { callee, condition, source } => format!(
            "does not meet condition {} of {callee} at {}",
            condition + 1,
            place(package, *source)
        ),
        End::Broken { claim, source, .. } => format!(
            "does not keep claim {} about the loop at {}",
            claim + 1,
            place(package, *source)
        ),
        End::NoObject { callee, param, source } => format!(
            "gives {callee} no valid object for parameter {} at {}",
            param + 1,
            place(package, *source)
        ),
        End::Ruleless { callee, rule, source } => format!(
            "breaks rule {} of what {callee} is given at {}",
            rule + 1,
            place(package, *source)
        ),
        End::Misstep { ty, source } => format!(
            "changes {} in a way that its type does not allow at {}",
            type_name(package, ty),
            place(package, *source)
        ),
        End::Unkept { ty, rule, source } => {
            let (rule, ty) = (rule + 1, type_name(package, ty));
            format!("breaks rule {rule} of {ty} at {}", place(package, *source))
        }
        End::Race { ty, source } => format!(
            "uses bytes of {} that another task may use at the same time at {}",
            type_name(package, ty),
            place(package, *source)
        ),
        End::Impossible => "cannot run".into(),
        End::Unsupported(what) => format!("cannot be run: {what}"),
    }
}
