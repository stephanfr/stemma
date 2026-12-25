//! All items that belong together, resolved against one package.

use std::collections::HashMap;

use stemma_core::ast::Package;

use crate::checked::{Contract, Loop};
use crate::resolve::{Definitions, contract, definition, knows, loops};
use crate::syntax::Item;
use crate::{Error, Place};

/// `O` says where an item comes from, such as its file.
#[derive(Debug, Clone)]
pub struct Set<O> {
    pub contracts: Vec<(O, Contract)>,
    pub loops: Vec<(O, Loop)>,
    /// Contracts for functions that the package could not translate.
    pub untranslated: Vec<(O, Place, String)>,
    /// Contracts for functions that the package does not have.
    pub unknown: Vec<(O, Error)>,
}

impl<O: Clone> Set<O> {
    /// Fails at the first item that makes no sense, with its origin.
    pub fn new(items: &[(O, Item)], package: &Package) -> Result<Set<O>, (O, Error)> {
        let fail = |origin: &O| {
            let origin = origin.clone();
            move |e| (origin, e)
        };
        let mut seen: HashMap<&str, ()> = HashMap::new();
        for (origin, item) in items {
            if let Item::Define(d) = item
                && seen.insert(&d.name, ()).is_some()
            {
                let message = format!("`{}` is defined twice", d.name);
                return Err((origin.clone(), Error { at: d.at, message }));
            }
        }
        let definitions =
            Definitions::new(items.iter().map(|(_, item)| item)).expect("no name comes twice");
        let mut set =
            Set { contracts: vec![], loops: vec![], untranslated: vec![], unknown: vec![] };
        let mut known: HashMap<String, ()> = HashMap::new();
        for (origin, item) in items {
            match item {
                Item::Define(d) => {
                    definition(d, &definitions, package).map_err(fail(origin))?;
                }
                Item::Contract(c) => {
                    let found = match contract(c, &definitions, package) {
                        Err(e) if !knows(package, &c.function) => {
                            set.unknown.push((origin.clone(), e));
                            continue;
                        }
                        found => found.map_err(fail(origin))?,
                    };
                    if found.is_empty() {
                        set.untranslated.push((origin.clone(), c.at, c.function.clone()));
                    }
                    for one in found {
                        if known.insert(one.instance.clone(), ()).is_some() {
                            let message = format!("`{}` has two contracts", c.function);
                            return Err((origin.clone(), Error { at: c.at, message }));
                        }
                        set.contracts.push((origin.clone(), one));
                    }
                }
                Item::Loop(l) => {
                    let found = match loops(l, &definitions, package) {
                        Err(e) if !knows(package, &l.function) => {
                            set.unknown.push((origin.clone(), e));
                            continue;
                        }
                        found => found.map_err(fail(origin))?,
                    };
                    if found.is_empty() {
                        set.untranslated.push((origin.clone(), l.at, l.function.clone()));
                    }
                    for one in found {
                        let same = |l: &Loop| (&l.instance, &l.id) == (&one.instance, &one.id);
                        if set.loops.iter().any(|(_, l)| same(l)) {
                            let message =
                                format!("loop {} of `{}` is here twice", l.number, l.function);
                            return Err((origin.clone(), Error { at: l.at, message }));
                        }
                        set.loops.push((origin.clone(), one));
                    }
                }
            }
        }
        Ok(set)
    }
}
