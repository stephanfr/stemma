//! Contracts from chapter files, for the commands that work without a server.

use std::collections::HashSet;
use std::path::PathBuf;

use stemma_core::ast::Package;
use stemma_engine::contract::{Fault, Problem, examine};
use stemma_engine::{Contracts, Options, shown};
use stemma_spec::checked::{Contract, Loop, Rule};
use stemma_spec::set::Set;
use stemma_spec::syntax::{Item, Requirement};
use stemma_spec::{Place, chapter};

use crate::check::{HELPED, in_parallel};
use crate::files;
use crate::helpers::Helpers;

pub struct Specs(Set<String>);

impl Specs {
    /// Reads chapters. Everything in them has to make sense for this package.
    pub fn read(paths: &[PathBuf], package: &Package) -> crate::Result<Specs> {
        let mut items: Vec<(String, Item)> = vec![];
        for path in paths {
            let file = path.display().to_string();
            let text = String::from_utf8(files::bytes(path)?)
                .map_err(|_| format!("{file}: this is not text"))?;
            let parts = chapter::read(&text).map_err(|e| format!("{file}:{e}"))?;
            items.extend(chapter::items(&parts).map(|item| (file.clone(), item.clone())));
        }
        let set = Set::new(&items, package).map_err(|(file, e)| format!("{file}:{e}"))?;
        match set.unknown.first() {
            Some((file, e)) => Err(format!("{file}:{e}").into()),
            None => Ok(Specs(set)),
        }
    }

    /// File, place and function.
    pub fn untranslated(&self) -> &[(String, Place, String)] {
        &self.0.untranslated
    }

    pub fn requirements(&self) -> &[(String, Requirement)] {
        &self.0.requirements
    }

    /// The contracts of the functions with this name.
    pub fn named<'a>(&'a self, function: &str) -> impl Iterator<Item = &'a Contract> {
        self.0.contracts.iter().map(|(_, c)| c).filter(move |c| c.function == function)
    }

    pub fn by_instance(&self) -> Contracts<'_> {
        Contracts::of(&self.0)
    }

    /// The place of a rule of a type.
    pub fn rule(&self, rule: &Rule) -> String {
        match self.0.place(rule) {
            Some((file, at)) => format!("{file}:{}:{}", at.line, at.column),
            None => rule.ty.clone(),
        }
    }

    /// The place of something that is claimed about a loop.
    pub fn claim(&self, instance: &str, id: &str, claim: usize) -> String {
        let one = |l: &Loop| l.instance == instance && l.id == id;
        let (file, l) = self.0.loops.iter().find(|(_, l)| one(l)).expect("it was claimed");
        let at = l.keeps[claim].0;
        format!("{file}:{}:{}", at.line, at.column)
    }

    pub fn place(&self, instance: &str, at: Place) -> String {
        let found = self.0.contracts.iter().find(|(_, c)| c.instance == instance);
        let file = found.map_or("?", |(file, _)| file);
        format!("{file}:{}:{}", at.line, at.column)
    }

    /// Prints what is wrong with the contracts themselves, or `only` with those
    /// of these functions. `false` if that is more than a remark, so that no
    /// proof with them would mean anything.
    pub fn examine(
        &self,
        package: &Package,
        options: &Options,
        helpers: Option<&Helpers>,
        only: Option<&HashSet<&str>>,
    ) -> bool {
        let mut fine = true;
        let wanted = |c: &Contract| only.is_none_or(|only| only.contains(c.instance.as_str()));
        let these: Vec<_> = self.0.contracts.iter().filter(|(_, c)| wanted(c)).collect();
        let results = in_parallel(&these, |(_, c)| {
            let helpers = helpers.filter(|_| these.len() >= HELPED);
            let settled = helpers.and_then(|h| h.examine(&c.instance));
            settled.unwrap_or_else(|| examine(package, c, options))
        });
        for ((_, c), problems) in these.iter().zip(results) {
            for Problem { at, what, example } in problems {
                fine &= !what.is_error();
                let case = |i: usize| c.cases[i].at.line;
                let text = match &what {
                    Fault::NotExhaustive => "no case says what happens".to_string(),
                    Fault::Overlap(a, _) => {
                        format!("this case and the one in line {} apply at once", case(*a))
                    }
                    Fault::Unreachable(_) => "remark: this case never applies".to_string(),
                    Fault::Impossible => "no caller can meet what this contract requires".into(),
                    Fault::Trivial => {
                        "remark: any implementation would satisfy this contract".into()
                    }
                    Fault::Undecided(reason) => format!("this could not be decided: {reason}"),
                };
                println!("{}: {}: {text}", self.place(&c.instance, at), c.function);
                if let Some(values) = example {
                    let params = c.params.iter().map(|p| (p.name.as_str(), p.refers.as_ref()));
                    let params: Vec<_> = params.collect();
                    let shown = shown(package, &params, &values);
                    let named = params.iter().zip(shown);
                    let named: Vec<_> =
                        named.filter_map(|(p, v)| Some(format!("{} = {}", p.0, v?))).collect();
                    println!("    for {}", named.join(", "));
                }
            }
        }
        fine
    }
}
