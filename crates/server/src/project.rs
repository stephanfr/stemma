//! One commit and its code, taken together: what has to be proved, and under
//! which keys the answers are kept.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use stemma_core::ast::{Package, Program};
use stemma_engine::Contracts;
use stemma_engine::key::{Index, Needed};
use stemma_spec::checked;
use stemma_spec::resolve::{knows, knows_type};
use stemma_spec::set::Set;
use stemma_spec::syntax::Item;
use stemma_store::history::{Code, Head};
use stemma_store::items::{Closure, Formal, closures, formals};
use stemma_store::proofs::{Job, Stored, Subject};
use stemma_store::{Hash, Result};
use stemma_worker::job::{Question, Request, options};
use uuid::Uuid;

pub struct Project {
    pub head: Head,
    pub code: Code,
    pub formals: Vec<Formal>,
    pub closures: HashMap<Uuid, Closure>,
    pub units: Vec<Unit>,
    /// Items that make no sense for the code, and why.
    pub problems: Vec<(Uuid, String)>,
}

/// A package that has been read, with what makes its keys quick.
pub struct Loaded {
    pub package: Package,
    pub index: Index,
}

/// One package with the specs that apply to it.
pub struct Unit {
    pub stored: Stored,
    pub loaded: Arc<Loaded>,
    pub set: Set<Uuid>,
    /// One for each program of the package, in the same order.
    pub programs: Vec<Task>,
    /// One for each contract of the set, in the same order.
    pub contracts: Vec<Job>,
}

pub enum Task {
    Prove(Job),
    /// The contract is taken on trust.
    Assumed,
    /// The adapter could not translate all of it, so there is nothing to ask.
    Gap(String),
}

impl Unit {
    pub fn package(&self) -> &Package {
        &self.loaded.package
    }

    pub fn contracts(&self) -> Contracts<'_> {
        Contracts::of(&self.set)
    }

    /// The item with the contract for a function.
    pub fn item(&self, instance: &str) -> Option<Uuid> {
        self.set.contracts.iter().find(|(_, c)| c.instance == instance).map(|(id, _)| *id)
    }
}

impl Project {
    pub fn new(
        head: Head,
        code: Code,
        packages: Vec<(Stored, Arc<Loaded>)>,
        cross_check: bool,
    ) -> Result<Project> {
        let formals = formals(&head.state)?;
        let closures = closures(&formals)?;
        let mut project =
            Project { head, code, formals, closures, units: vec![], problems: vec![] };
        // Each package has only some of the types and functions. A contract is
        // wrong if a package that has its function says so; a definition only if
        // no package can use it.
        let mut failed: HashMap<Uuid, (usize, String)> = HashMap::new();
        let count = packages.len();
        for (stored, loaded) in packages {
            let (set, wrong) = project.resolve(&loaded.package);
            for (item, message) in wrong {
                let one = failed.entry(item).or_insert((0, message));
                one.0 += 1;
            }
            let unit = project.unit(stored, loaded, set, cross_check);
            project.units.push(unit);
        }
        for f in &project.formals {
            let is_contract = !matches!(f.item, Item::Define(_) | Item::Requirement(_));
            if let Some((times, message)) = failed.remove(&f.id)
                && (is_contract || times == count)
            {
                project.problems.push((f.id, message));
                continue;
            }
            let unknown = project.units.iter().flat_map(|u| &u.set.unknown);
            let all: Vec<_> = unknown.filter(|(id, _)| *id == f.id).collect();
            if is_contract && count > 0 && all.len() == count {
                project.problems.push((f.id, all[0].1.message.clone()));
            }
        }
        Ok(project)
    }

    pub fn formal(&self, item: Uuid) -> Option<&Formal> {
        self.formals.iter().find(|f| f.id == item)
    }

    /// Everything that fits this package, and what does not.
    fn resolve(&self, package: &Package) -> (Set<Uuid>, Vec<(Uuid, String)>) {
        let mut items: Vec<(Uuid, Item)> =
            self.formals.iter().map(|f| (f.id, f.item.clone())).collect();
        let mut wrong = vec![];
        loop {
            let (item, error) = match Set::new(&items, package) {
                Ok(set) => return (set, wrong),
                Err(failed) => failed,
            };
            let name = self.formal(item).map_or("", |f| f.item.name());
            let mut gone = HashSet::from([item]);
            for f in &self.formals {
                let uses = self.closures[&f.id].definitions.contains(&item);
                if !uses || !gone.insert(f.id) || !items.iter().any(|(id, _)| *id == f.id) {
                    continue;
                }
                let relevant = match &f.item {
                    Item::Contract(c) => knows(package, &c.function),
                    Item::Loop(l) => knows(package, &l.function),
                    Item::Type(t) => knows_type(package, &t.name),
                    Item::Define(_) => true,
                    // It stands and falls with the contracts that it names.
                    Item::Requirement(_) => false,
                };
                if relevant {
                    wrong.push((
                        f.id,
                        format!("it uses `{name}`, which is wrong: {}", error.message),
                    ));
                }
            }
            wrong.push((item, error.message));
            // At least one item goes each time, so this ends.
            items.retain(|(id, _)| !gone.contains(id));
        }
    }

    fn unit(&self, stored: Stored, loaded: Arc<Loaded>, set: Set<Uuid>, cross: bool) -> Unit {
        let (package, index) = (&loaded.package, &loaded.index);
        let options = options(cross);
        let contracts = Contracts::of(&set);
        let owner: HashMap<&str, Uuid> =
            set.contracts.iter().map(|(id, c)| (c.instance.as_str(), *id)).collect();
        // The items that a question needs: contracts, rules of types, claims about
        // loops, and all they reach.
        let job = |key: Hash, question: Question, symbol: &str, needed: Needed| {
            let contracts = needed.contracts.iter();
            let ids: Vec<(&String, Uuid)> =
                contracts.filter_map(|i| Some((i, *owner.get(i.as_str())?))).collect();
            let claimed =
                |l: &checked::Loop| needed.loops.contains(&(l.instance.clone(), l.id.clone()));
            let loops = set.loops.iter().filter(|(_, l)| claimed(l)).map(|(id, _)| *id);
            let mut items: HashSet<Uuid> = HashSet::new();
            let types = set.types.iter().filter(|(_, name, _)| needed.types.contains(name));
            let types = types.map(|(id, _, _)| *id);
            for id in ids.iter().map(|(_, id)| *id).chain(loops).chain(types) {
                items.insert(id);
                items.extend(&self.closures[&id].definitions);
            }
            // In a fixed order, though it does not matter for the answer.
            let specs = self.formals.iter().filter(|f| items.contains(&f.id));
            let specs =
                specs.filter_map(|f| self.head.state[&f.id].body.formal().map(String::from));
            let (Question::Program { instance, .. } | Question::Contract { instance }) = &question;
            let subject = Subject {
                repo: stored.repo.clone(),
                language: stored.language.clone(),
                symbol: symbol.into(),
                instance: instance.clone(),
            };
            let property = match &question {
                Question::Program { .. } => "program",
                Question::Contract { .. } => "contract",
            };
            let specs = specs.collect();
            let request = Request { question, package: stored.hash, specs, cross_check: cross };
            let closure = |id: Uuid| self.closures[&id].hash;
            Job {
                key,
                property: property.into(),
                subject,
                contracts: ids.iter().map(|(i, id)| ((*i).clone(), *id, closure(*id))).collect(),
                request: request.json(),
            }
        };
        let program = |p: &Program| {
            if contracts.get(p.instance.as_str()).is_some_and(|c| c.assumed.is_some()) {
                return Task::Assumed;
            }
            let own = package.gaps.iter().find(|g| g.instance.as_ref() == Some(&p.instance));
            if let Some(gap) = own {
                return Task::Gap(format!("{}: {}", gap.reason, gap.explanation));
            }
            let (key, needed) = index.program(package, p, &contracts, &options);
            let question = Question::Program { instance: p.instance.clone(), view: p.view };
            Task::Prove(job(key, question, &p.symbol, needed))
        };
        // A large package has thousands of these, and none needs another.
        let count = std::thread::available_parallelism().map_or(1, |n| n.get());
        let part = package.programs.len().div_ceil(count).max(1);
        let some = |part: &[Program]| part.iter().map(program).collect::<Vec<Task>>();
        let programs = std::thread::scope(|scope| {
            let parts = package.programs.chunks(part);
            let parts: Vec<_> = parts.map(|part| scope.spawn(|| some(part))).collect();
            parts.into_iter().flat_map(|p| p.join().expect("it does not panic")).collect()
        });
        let symbol = |instance: &str| {
            let programs = package.programs.iter().map(|p| (&p.instance, &p.symbol));
            let declared = package.declarations.iter().map(|d| (&d.instance, &d.symbol));
            let mut all = programs.chain(declared);
            all.find(|(i, _)| *i == instance).map_or(String::new(), |(_, s)| s.clone())
        };
        let examined = set.contracts.iter().map(|(_, c)| {
            let key = index.contract(package, c, &options);
            let question = Question::Contract { instance: c.instance.clone() };
            let contracts = [c.instance.clone()].into();
            let types = c.types().into_iter().map(String::from).collect();
            let needed = Needed { contracts, types, ..Needed::default() };
            job(key, question, &symbol(&c.instance), needed)
        });
        let examined = examined.collect();
        drop(contracts);
        Unit { stored, loaded, set, programs, contracts: examined }
    }

    /// What has to be asked for one chapter: about the functions it speaks of,
    /// and about those whose contracts they can rely on, all the way down.
    pub fn jobs_for(&self, chapter: &str) -> Vec<&Job> {
        let own: HashSet<Uuid> =
            self.formals.iter().filter(|f| f.chapter == chapter).map(|f| f.id).collect();
        let contracts = self.units.iter().flat_map(|u| &u.set.contracts);
        let contracts = contracts.filter(|(id, _)| own.contains(id)).map(|(_, c)| &c.instance);
        let loops = self.units.iter().flat_map(|u| &u.set.loops);
        let loops = loops.filter(|(id, _)| own.contains(id)).map(|(_, l)| &l.instance);
        let mut waiting: Vec<&str> = contracts.chain(loops).map(String::as_str).collect();
        let mut by_function: HashMap<&str, Vec<&Job>> = HashMap::new();
        for job in self.jobs() {
            by_function.entry(&job.subject.instance).or_default().push(job);
        }
        let mut found = vec![];
        while let Some(function) = waiting.pop() {
            // Each one only once.
            for job in by_function.remove(function).into_iter().flatten() {
                waiting.extend(job.contracts.iter().map(|(name, _, _)| name.as_str()));
                found.push(job);
            }
        }
        found
    }

    /// Everything that a solver has to be asked for.
    pub fn jobs(&self) -> Vec<&Job> {
        let programs = self.units.iter().flat_map(|u| &u.programs).filter_map(|t| match t {
            Task::Prove(job) => Some(job),
            _ => None,
        });
        self.units.iter().flat_map(|u| &u.contracts).chain(programs).collect()
    }
}
