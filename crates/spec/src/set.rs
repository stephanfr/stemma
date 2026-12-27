//! All items that belong together, resolved against one package.

use std::collections::{HashMap, HashSet};

use stemma_core::ast::Package;

use crate::checked::{Contract, Loop, Rule, Shared};
use crate::resolve::{
    Definitions, contract, definition, knows, knows_type, loops, objects, shared, type_rules, valid,
};
use crate::syntax::{Item, Requirement};
use crate::{Error, Place};

/// `O` says where an item comes from, such as its file.
#[derive(Debug, Clone)]
pub struct Set<O> {
    pub contracts: Vec<(O, Contract)>,
    pub loops: Vec<(O, Loop)>,
    /// The types with rules, by their name in the source, and where each rule
    /// stands.
    pub types: Vec<(O, String, Vec<Place>)>,
    /// What these say about each object of a type, by its name in the package.
    pub objects: HashMap<String, Vec<Rule>>,
    /// The types whose objects several tasks use at the same time.
    pub shared: HashMap<String, Shared>,
    /// What the functions without a contract are checked for: that they work
    /// with every valid argument. No caller relies on these.
    pub valid: Vec<Contract>,
    /// Why others without a contract cannot be checked, by instance.
    pub unclear: Vec<(String, String)>,
    /// Whether there are contracts for the functions they name is not looked at.
    pub requirements: Vec<(O, Requirement)>,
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
        let (mut seen, mut types, mut required) = (HashMap::new(), HashMap::new(), HashMap::new());
        for (origin, item) in items {
            let (known, message) = match item {
                Item::Define(d) => (&mut seen, format!("`{}` is defined twice", d.name)),
                Item::Type(t) => (&mut types, format!("`{}` has rules in two places", t.name)),
                Item::Requirement(r) => (&mut required, format!("{:?} is here twice", r.name)),
                Item::Contract(_) | Item::Loop(_) => continue,
            };
            if known.insert(item.name(), ()).is_some() {
                return Err((origin.clone(), Error { at: item.at(), message }));
            }
        }
        let definitions =
            Definitions::new(items.iter().map(|(_, item)| item)).expect("no name comes twice");
        let mut set = Set {
            contracts: vec![],
            loops: vec![],
            types: vec![],
            objects: HashMap::new(),
            shared: HashMap::new(),
            valid: vec![],
            unclear: vec![],
            requirements: vec![],
            untranslated: vec![],
            unknown: vec![],
        };
        let mut known: HashMap<String, ()> = HashMap::new();
        let mut tried: HashSet<&str> = HashSet::new();
        for (origin, item) in items {
            match item {
                Item::Define(d) => {
                    definition(d, &definitions, package).map_err(fail(origin))?;
                }
                Item::Type(t) => match type_rules(t, &definitions, package) {
                    Err(e) if !knows_type(package, &t.name) => {
                        set.unknown.push((origin.clone(), e))
                    }
                    found => {
                        let name = found.map_err(fail(origin))?;
                        if set.types.iter().any(|(_, other, _)| *other == name) {
                            let message = format!("`{name}` has rules in two places");
                            return Err((origin.clone(), Error { at: t.at, message }));
                        }
                        let more = t.positions.iter().map(|p| p.at);
                        let more = more.chain(t.ring.iter().map(|r| r.at));
                        let places = t.always.iter().map(|e| e.at).chain(more).collect();
                        set.types.push((origin.clone(), name, places));
                    }
                },
                Item::Requirement(r) => set.requirements.push((origin.clone(), r.clone())),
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
        // What is wrong with one of them was found above.
        set.objects = objects(&definitions, package).unwrap_or_default();
        set.shared = shared(&definitions, package).unwrap_or_default();
        let valid = valid(&definitions, package);
        for p in &package.programs {
            if known.contains_key(&p.instance) || !tried.insert(&p.instance) {
                continue;
            }
            match valid(p) {
                Ok(c) => {
                    let pointers = c.params.iter().any(|p| p.ty.holds_pointers(package));
                    if pointers || !c.types().is_empty() {
                        set.valid.push(c);
                    }
                }
                Err(reason) => set.unclear.push((p.instance.clone(), reason)),
            }
        }
        Ok(set)
    }

    /// Where a rule of a type stands.
    pub fn place(&self, rule: &Rule) -> Option<(&O, Place)> {
        let (origin, _, places) = self.types.iter().find(|(_, name, _)| *name == rule.ty)?;
        Some((origin, *places.get(rule.number)?))
    }
}
