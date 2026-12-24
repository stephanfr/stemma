//! Contracts from chapter files, for the commands that work without a server.

use std::collections::HashMap;
use std::path::PathBuf;

use stemma_core::ast::Package;
use stemma_engine::contract::{Fault, Problem, examine};
use stemma_engine::{Contracts, Options};
use stemma_spec::checked::Contract;
use stemma_spec::resolve::{Definitions, contract, definition};
use stemma_spec::syntax::Item;
use stemma_spec::{Place, chapter};

use crate::check::in_parallel;
use crate::files;

#[derive(Default)]
pub struct Specs {
    pub contracts: Vec<Contract>,
    /// The file of each contract.
    files: Vec<String>,
    /// Contracts for functions that were not translated.
    pub untranslated: Vec<(String, Place, String)>,
}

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
        let mut seen: HashMap<&str, Place> = HashMap::new();
        for (file, item) in &items {
            if matches!(item, Item::Define(_)) && seen.insert(item.name(), item.at()).is_some() {
                let (at, name) = (item.at(), item.name());
                return Err(
                    format!("{file}:{}:{}: `{name}` is defined twice", at.line, at.column).into()
                );
            }
        }
        let definitions = Definitions::new(items.iter().map(|(_, item)| item))?;
        let mut specs = Specs::default();
        let mut known: HashMap<String, String> = HashMap::new();
        for (file, item) in &items {
            match item {
                Item::Define(d) => {
                    definition(d, &definitions, package).map_err(|e| format!("{file}:{e}"))?;
                }
                Item::Contract(c) => {
                    let found =
                        contract(c, &definitions, package).map_err(|e| format!("{file}:{e}"))?;
                    if found.is_empty() {
                        specs.untranslated.push((file.clone(), c.at, c.function.clone()));
                    }
                    for one in found {
                        let place = format!("{file}:{}", c.at.line);
                        if let Some(other) = known.insert(one.instance.clone(), place.clone()) {
                            return Err(format!(
                                "{place}: `{}` has a contract already, at {other}",
                                c.function
                            )
                            .into());
                        }
                        specs.contracts.push(one);
                        specs.files.push(file.clone());
                    }
                }
            }
        }
        Ok(specs)
    }

    pub fn by_instance(&self) -> Contracts<'_> {
        self.contracts.iter().map(|c| (c.instance.as_str(), c)).collect()
    }

    pub fn place(&self, instance: &str, at: Place) -> String {
        let i = self.contracts.iter().position(|c| c.instance == instance);
        let file = i.map_or("?", |i| &self.files[i]);
        format!("{file}:{}:{}", at.line, at.column)
    }

    /// Prints what is wrong with the contracts themselves. `false` if that is
    /// more than a remark, so that no proof with them would mean anything.
    pub fn examine(&self, package: &Package, options: &Options) -> bool {
        let mut fine = true;
        let results = in_parallel(&self.contracts, |c| examine(package, c, options));
        for (c, problems) in self.contracts.iter().zip(results) {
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
                    let named = c.params.iter().zip(values);
                    let named: Vec<_> = named.map(|(p, v)| format!("{} = {v}", p.name)).collect();
                    println!("    for {}", named.join(", "));
                }
            }
        }
        fine
    }
}
