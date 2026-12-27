//! The key of a proof: a hash of everything that can change the answer.
//!
//! Where it is hard to tell whether something matters, it is part of the key. A
//! key that is too wide costs time; one that is too narrow gives a wrong answer.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::sync::OnceLock;

use sha2::{Digest, Sha256};
use stemma_core::ast::*;
use stemma_core::{FORMAT_VERSION, canonical};
use stemma_solver::z3_version;
use stemma_spec::checked::Contract;

use crate::check::Options;
use crate::contract::Contracts;
use crate::execute::{may_wait, programs_by_view};
use crate::facts::Fact;
use crate::loops::objects;
use crate::shared::may_be_followed;

/// The identity of this engine: a hash of its source code.
pub const ENGINE: &str = env!("STEMMA_ENGINE");

/// Engines with the same name give the same answers.
pub fn engine() -> String {
    format!("{ENGINE} z3 {}", z3_version())
}

/// What an answer about a program can depend on. Other specs can be left out.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Needed {
    /// The functions whose contracts count.
    pub contracts: BTreeSet<String>,
    /// The types whose rules count, by their name in the source.
    pub types: BTreeSet<String>,
    /// The loops about which something is claimed: program and ID.
    pub loops: BTreeSet<(String, String)>,
}

/// What the keys for one package have in common, so that many of them can be
/// made quickly. The keys are the same as without it.
pub struct Index {
    /// Types, then globals: what stands for each in a key.
    entries: Vec<String>,
    /// Which entries each entry mentions.
    inside: Vec<Mentions>,
    /// Entries whose names could be written differently inside a text. They
    /// count as mentioned everywhere.
    always: Mentions,
    names: Names,
    declarations: HashMap<String, Vec<usize>>,
    programs: HashMap<String, Vec<usize>>,
    /// By instance, and whether for safety.
    by_view: HashMap<(String, bool), usize>,
    gaps: HashMap<String, Vec<String>>,
    /// Of functions without a program.
    other_gaps: Vec<String>,
    /// Each program in canonical form, made when it is needed first.
    canonical: Vec<OnceLock<(String, Mentions)>>,
}

/// A set of entries.
#[derive(Clone, Default)]
struct Mentions(Vec<u64>);

impl Mentions {
    fn add(&mut self, i: usize) {
        if self.0.len() <= i / 64 {
            self.0.resize(i / 64 + 1, 0);
        }
        self.0[i / 64] |= 1 << (i % 64);
    }

    fn add_all(&mut self, other: &Mentions) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }

    fn has(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|word| word >> (i % 64) & 1 == 1)
    }
}

/// Finds names anywhere in a text, also inside longer words. A tree by bytes.
#[derive(Default)]
struct Names(Vec<Node>);

#[derive(Default)]
struct Node {
    next: Vec<(u8, usize)>,
    entries: Vec<usize>,
}

impl Names {
    fn add(&mut self, name: &str, entry: usize) {
        if self.0.is_empty() {
            self.0.push(Node::default());
        }
        let mut at = 0;
        for byte in name.bytes() {
            at = match self.step(at, byte) {
                Some(next) => next,
                None => {
                    let new = self.0.len();
                    self.0.push(Node::default());
                    self.0[at].next.push((byte, new));
                    new
                }
            };
        }
        self.0[at].entries.push(entry);
    }

    fn step(&self, at: usize, byte: u8) -> Option<usize> {
        self.0.get(at)?.next.iter().find(|(b, _)| *b == byte).map(|(_, next)| *next)
    }

    fn mentions(&self, text: &str) -> Mentions {
        let mut found = Mentions::default();
        let bytes = text.as_bytes();
        for start in 0..bytes.len() {
            let mut at = 0;
            for byte in &bytes[start..] {
                let Some(next) = self.step(at, *byte) else { break };
                at = next;
                self.0[at].entries.iter().for_each(|entry| found.add(*entry));
            }
        }
        found
    }
}

/// A text, and what is mentioned in the parts that are done. Names have no line
/// breaks, so none can lie across two parts that end with one.
struct Text<'i> {
    index: &'i Index,
    text: String,
    done: usize,
    mentions: Mentions,
}

impl Text<'_> {
    fn scan(&mut self) {
        self.mentions.add_all(&self.index.names.mentions(&self.text[self.done..]));
        self.done = self.text.len();
    }

    /// Adds a program in canonical form.
    fn program(&mut self, package: &Package, i: usize) {
        let (text, mentions) = self.index.canonical[i].get_or_init(|| {
            let text = canonical(package, &package.programs[i]);
            let mentions = self.index.names.mentions(&text);
            (text, mentions)
        });
        if !self.text.ends_with('\n') || !text.ends_with('\n') {
            self.text += text;
            return;
        }
        self.scan();
        self.text += text;
        self.done = self.text.len();
        self.mentions.add_all(mentions);
    }

    /// Adds the types and globals that the text mentions, and those they
    /// mention.
    fn finish(mut self) -> Hash {
        self.scan();
        let index = self.index;
        let mut left: Vec<usize> = (0..index.entries.len()).collect();
        let mut last = self.mentions;
        last.add_all(&index.always);
        loop {
            let mut next = Mentions::default();
            let before = left.len();
            left.retain(|i| {
                let found = last.has(*i);
                if found {
                    self.text += &index.entries[*i];
                    self.text.push('\n');
                    next.add_all(&index.inside[*i]);
                }
                !found
            });
            if left.len() == before {
                return Sha256::digest(self.text.as_bytes()).into();
            }
            last = next;
        }
    }
}

impl Index {
    pub fn new(package: &Package) -> Index {
        let types = package.types.iter().map(|t| (t.name.as_str(), format!("{t:?}")));
        let globals = package.globals.iter().map(|g| (g.name.as_str(), format!("{g:?}")));
        let (mut names, mut always) = (Names::default(), Mentions::default());
        let mut entries = vec![];
        for (i, (name, entry)) in types.chain(globals).enumerate() {
            match name.is_empty() || !plain(name) {
                true => always.add(i),
                false => names.add(name, i),
            }
            entries.push(entry);
        }
        let mut declarations: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, d) in package.declarations.iter().enumerate() {
            declarations.entry(d.instance.clone()).or_default().push(i);
        }
        let mut programs: HashMap<String, Vec<usize>> = HashMap::new();
        let mut by_view = HashMap::new();
        for (i, p) in package.programs.iter().enumerate() {
            programs.entry(p.instance.clone()).or_default().push(i);
            for safety in [true, false] {
                let other = if safety { View::Contract } else { View::Safety };
                if p.view != other {
                    by_view.insert((p.instance.clone(), safety), i);
                }
            }
        }
        let mut gaps: HashMap<String, Vec<String>> = HashMap::new();
        let mut other_gaps = vec![];
        for g in &package.gaps {
            let text = format!("{:?} {:?}", g.symbol, g.reason);
            match &g.instance {
                Some(instance) => gaps.entry(instance.clone()).or_default().push(text),
                None => other_gaps.push(text),
            }
        }
        Index {
            inside: entries.iter().map(|entry| names.mentions(entry)).collect(),
            entries,
            always,
            names,
            declarations,
            programs,
            by_view,
            gaps,
            other_gaps,
            canonical: package.programs.iter().map(|_| OnceLock::new()).collect(),
        }
    }

    fn text(&self, head: String) -> Text<'_> {
        Text { index: self, text: head, done: 0, mentions: Mentions::default() }
    }

    /// The question that [`crate::check`] answers about a program. `package` is
    /// the one that the index was made for, and has the program.
    pub fn program(
        &self,
        package: &Package,
        program: &Program,
        contracts: &Contracts,
        options: &Options,
    ) -> (Hash, Needed) {
        let mut all = self.text(head("program", package, options));
        let mut needed = Needed::default();
        let safety = program.view != View::Contract;
        let of = |name: &str| self.programs.get(name).map_or(&[][..], |all| &all[..]);
        let itself = |i: &&usize| std::ptr::eq(&package.programs[**i], program);
        let itself = of(&program.instance).iter().find(itself);
        let itself = *itself.expect("the package has the program");
        // Whether the contract is proved of this program or of another one.
        writeln!(all.text, "programs for it {}", of(&program.instance).len()).unwrap();

        // The program, and every one that may be inlined into it. More than the
        // limits allow, if it comes to that.
        let mut seen: HashSet<&str> = HashSet::new();
        let mut waiting: Vec<&str> = vec![&program.instance];
        while let Some(name) = waiting.pop() {
            if !seen.insert(name) {
                continue;
            }
            let text = &mut all.text;
            writeln!(text, "function {name:?}").unwrap();
            for i in self.declarations.get(name).into_iter().flatten() {
                writeln!(text, "{:?}", package.declarations[*i]).unwrap();
            }
            let own = name == program.instance;
            if let Some(contract) = contracts.get(name) {
                promise(text, contract);
                needed.contracts.insert(name.to_string());
                needed.types.extend(contract.types().into_iter().map(String::from));
                // Its signature and exceptions still matter.
                for p in of(name).iter().map(|i| &package.programs[*i]) {
                    let params: Vec<_> = p.params.iter().map(|v| &v.ty).collect();
                    writeln!(text, "{params:?} {:?} {:?}", p.returns, p.raises).unwrap();
                }
                if !own {
                    if may_wait(package, contracts, name) {
                        writeln!(text, "others may run").unwrap();
                    }
                    if !may_be_followed(package, contracts, contract) {
                        continue;
                    }
                }
            }
            if own && !contracts.contains_key(name) {
                if let Some(valid) = contracts.valid.get(name) {
                    writeln!(text, "for valid arguments").unwrap();
                    promise(text, valid);
                    needed.types.extend(valid.types().into_iter().map(String::from));
                }
                if let Some(reason) = contracts.unclear.get(name) {
                    writeln!(text, "unclear {reason:?}").unwrap();
                }
            }
            let found = match own {
                true => Some(itself),
                false => self.by_view.get(&(name.to_string(), safety)).copied(),
            };
            let mut gaps: Vec<&String> = self.gaps.get(name).into_iter().flatten().collect();
            if found.is_none() {
                gaps.extend(&self.other_gaps);
            }
            gaps.sort();
            gaps.dedup();
            writeln!(text, "gaps {gaps:?}").unwrap();
            let Some(i) = found else { continue };
            all.program(package, i);
            let p = &package.programs[i];
            tried(&mut all.text, package, contracts, p);
            for block in &p.blocks {
                let id = block.loop_id.as_deref();
                if let Some(l) = id.and_then(|id| contracts.loops.get(&(name, id))) {
                    writeln!(all.text, "loop {:?}", l.without_places()).unwrap();
                    needed.loops.insert((l.instance.clone(), l.id.clone()));
                }
            }
            for statement in p.blocks.iter().flat_map(|b| &b.statements) {
                if let StatementKind::Call { callee: Callee::Direct(callee), .. } = &statement.kind
                {
                    waiting.push(callee);
                }
            }
        }
        (all.finish(), needed)
    }

    /// The question that [`crate::contract::examine`] answers about a contract.
    pub fn contract(&self, package: &Package, contract: &Contract, options: &Options) -> Hash {
        let mut all = self.text(head("contract", package, options));
        promise(&mut all.text, contract);
        all.finish()
    }
}

/// [`Index::program`] for a single key.
pub fn program(
    package: &Package,
    program: &Program,
    contracts: &Contracts,
    options: &Options,
) -> (Hash, Needed) {
    Index::new(package).program(package, program, contracts, options)
}

/// [`Index::contract`] for a single key.
pub fn contract(package: &Package, contract: &Contract, options: &Options) -> Hash {
    Index::new(package).contract(package, contract, options)
}

/// The question that [`crate::facts::facts`] answers about one branch.
pub fn fact(package: &Package, function: &Program, fact: &Fact, options: &Options) -> Hash {
    let mut text = head("fact", package, options);
    let programs = programs_by_view(package);
    let safety = function.view != View::Contract;
    let mut seen: HashSet<&str> = HashSet::new();
    let mut waiting: Vec<&str> = vec![&function.instance];
    while let Some(name) = waiting.pop() {
        if !seen.insert(name) {
            continue;
        }
        writeln!(text, "function {name:?}").unwrap();
        let Some(p) = programs.get(&(name, safety)).copied() else { continue };
        text += &canonical(package, p);
        writeln!(text, "build {:?}", p.build_hash).unwrap();
        for s in p.blocks.iter().flat_map(|b| &b.statements) {
            if let StatementKind::Call { callee: Callee::Direct(callee), .. } = &s.kind {
                waiting.push(callee);
            }
        }
    }
    writeln!(text, "{:?} {:?} {:?}", fact.path, fact.block, fact.never).unwrap();
    finish(text, package)
}

fn head(property: &str, package: &Package, options: &Options) -> String {
    let h = &package.header;
    let config: String = h.build_config_hash.iter().map(|b| format!("{b:02x}")).collect();
    format!(
        "stemma proof of a {property}\nengine {ENGINE}\nsolver {}\nformat {FORMAT_VERSION}\n\
         options {options:?}\nadapter {:?} {:?}\ntarget {:?} {:?} {}\nconfig {config}\n",
        z3_version(),
        h.adapter_name,
        h.adapter_version,
        h.target,
        h.byte_order,
        h.pointer_width,
    )
}

/// Definitions are filled in already, so all of them count.
/// Adds the rules that the loops of a program are tried with.
fn tried(text: &mut String, package: &Package, contracts: &Contracts, program: &Program) {
    if program.blocks.iter().all(|b| b.loop_id.is_none()) {
        return;
    }
    for (variable, ty) in objects(package, program) {
        if let Some(rules) = contracts.objects.get(ty.as_str()) {
            writeln!(text, "tried {variable:?} {rules:?}").unwrap();
        }
    }
}

fn promise(text: &mut String, contract: &Contract) {
    writeln!(text, "{:?}", contract.without_places()).unwrap();
}

/// A name that is written differently inside a text cannot be found there.
fn plain(name: &str) -> bool {
    name.chars().all(|c| !matches!(c, '"' | '\\') && !c.is_control())
}

/// Adds the types and globals that the text mentions, and those they mention.
fn finish(mut text: String, package: &Package) -> Hash {
    let mut types: Vec<(&str, String)> =
        package.types.iter().map(|t| (t.name.as_str(), format!("{t:?}"))).collect();
    let globals = package.globals.iter().map(|g| (g.name.as_str(), format!("{g:?}")));
    types.extend(globals);
    let mut looked_at = 0;
    while looked_at < text.len() {
        let mut more = String::new();
        types.retain(|(name, definition)| {
            let found = !plain(name) || text[looked_at..].contains(name);
            if found {
                more += definition;
                more.push('\n');
            }
            !found
        });
        looked_at = text.len();
        text += &more;
    }
    Sha256::digest(text.as_bytes()).into()
}

#[cfg(test)]
mod tests {
    use stemma_spec::set::Set;

    use super::*;

    /// The key without an index, step by step. It says what a key has to be.
    fn slow_program(
        package: &Package,
        program: &Program,
        contracts: &Contracts,
        options: &Options,
    ) -> (Hash, Needed) {
        let mut text = head("program", package, options);
        let mut needed = Needed::default();
        let programs = programs_by_view(package);
        let safety = program.view != View::Contract;
        // Whether the contract is proved of this program or of another one.
        let own_view = package.programs.iter().filter(|p| p.instance == program.instance).count();
        writeln!(text, "programs for it {own_view}").unwrap();

        // The program, and every one that may be inlined into it. More than the
        // limits allow, if it comes to that.
        let mut seen: HashSet<&str> = HashSet::new();
        let mut waiting: Vec<&str> = vec![&program.instance];
        while let Some(name) = waiting.pop() {
            if !seen.insert(name) {
                continue;
            }
            writeln!(text, "function {name:?}").unwrap();
            for d in package.declarations.iter().filter(|d| d.instance == name) {
                writeln!(text, "{d:?}").unwrap();
            }
            let own = name == program.instance;
            if let Some(contract) = contracts.get(name) {
                promise(&mut text, contract);
                needed.contracts.insert(name.to_string());
                needed.types.extend(contract.types().into_iter().map(String::from));
                // Its signature and exceptions still matter.
                for p in package.programs.iter().filter(|p| p.instance == name) {
                    let params: Vec<_> = p.params.iter().map(|v| &v.ty).collect();
                    writeln!(text, "{params:?} {:?} {:?}", p.returns, p.raises).unwrap();
                }
                if !own {
                    if may_wait(package, contracts, name) {
                        writeln!(text, "others may run").unwrap();
                    }
                    if !may_be_followed(package, contracts, contract) {
                        continue;
                    }
                }
            }
            if own && !contracts.contains_key(name) {
                if let Some(valid) = contracts.valid.get(name) {
                    writeln!(text, "for valid arguments").unwrap();
                    promise(&mut text, valid);
                    needed.types.extend(valid.types().into_iter().map(String::from));
                }
                if let Some(reason) = contracts.unclear.get(name) {
                    writeln!(text, "unclear {reason:?}").unwrap();
                }
            }
            let found = if own { Some(program) } else { programs.get(&(name, safety)).copied() };
            let gaps = package.gaps.iter().filter(|g| match &g.instance {
                Some(instance) => instance == name,
                None => found.is_none(),
            });
            let mut gaps: Vec<_> = gaps.map(|g| format!("{:?} {:?}", g.symbol, g.reason)).collect();
            gaps.sort();
            gaps.dedup();
            writeln!(text, "gaps {gaps:?}").unwrap();
            let Some(p) = found else { continue };
            text += &canonical(package, p);
            tried(&mut text, package, contracts, p);
            for block in &p.blocks {
                let id = block.loop_id.as_deref();
                if let Some(l) = id.and_then(|id| contracts.loops.get(&(name, id))) {
                    writeln!(text, "loop {:?}", l.without_places()).unwrap();
                    needed.loops.insert((l.instance.clone(), l.id.clone()));
                }
            }
            for statement in p.blocks.iter().flat_map(|b| &b.statements) {
                if let StatementKind::Call { callee: Callee::Direct(callee), .. } = &statement.kind
                {
                    waiting.push(callee);
                }
            }
        }
        (finish(text, package), needed)
    }

    fn slow_contract(package: &Package, contract: &Contract, options: &Options) -> Hash {
        let mut text = head("contract", package, options);
        promise(&mut text, contract);
        finish(text, package)
    }

    /// The same for a real package: STEMMA_PACKAGE names it. Only for some of its
    /// programs, since the slow way takes too long for all.
    #[test]
    #[ignore = "needs a package"]
    fn an_index_changes_no_key_of_a_package() {
        let content = std::fs::read(std::env::var("STEMMA_PACKAGE").unwrap()).unwrap();
        let package = stemma_core::read_binary(&content).unwrap();
        let set = Set::new(&[] as &[((), _)], &package).unwrap();
        let (contracts, index) = (Contracts::of(&set), Index::new(&package));
        for p in package.programs.iter().step_by(package.programs.len() / 150 + 1) {
            let options = Options::default();
            let wanted = slow_program(&package, p, &contracts, &options);
            assert_eq!(index.program(&package, p, &contracts, &options), wanted, "{}", p.instance);
        }
    }

    /// Returns how many keys were compared.
    fn compare(package: &Package, items: &[((), stemma_spec::syntax::Item)]) -> usize {
        let set = Set::new(items, package).unwrap_or_else(|(_, e)| panic!("{e}"));
        let contracts = Contracts::of(&set);
        let (index, options) = (Index::new(package), Options::default());
        for p in &package.programs {
            let (hash, needed) = index.program(package, p, &contracts, &options);
            let wanted = slow_program(package, p, &contracts, &options);
            assert_eq!((hash, needed), wanted, "{}", p.instance);
        }
        for (_, c) in &set.contracts {
            let wanted = slow_contract(package, c, &options);
            assert_eq!(index.contract(package, c, &options), wanted, "{}", c.instance);
        }
        package.programs.len() + set.contracts.len()
    }

    #[test]
    fn an_index_changes_no_key() {
        let read = |name: &str| {
            let path = format!("{}/../../tests/core/{name}", env!("CARGO_MANIFEST_DIR"));
            std::fs::read_to_string(path).unwrap()
        };
        let mut count = 0;
        for name in ["contracts", "loops", "objects", "shared"] {
            let package = stemma_core::read_text(&read(&format!("{name}.core"))).unwrap();
            let chapter = read(&format!("{name}.md"));
            let formal = stemma_spec::chapter::read(&chapter).unwrap().into_iter();
            let formal = formal.filter_map(|part| match part {
                stemma_spec::chapter::Part::Formal { items, .. } => Some(items),
                stemma_spec::chapter::Part::Prose { .. } => None,
            });
            let items: Vec<_> = formal.flatten().map(|item| ((), item)).collect();
            count += compare(&package, &items);
        }
        for name in ["engine", "sample", "languages"] {
            let package = stemma_core::read_text(&read(&format!("{name}.core"))).unwrap();
            count += compare(&package, &[]);
        }
        assert!(count > 100, "{count}");
    }

    #[test]
    fn names_are_found_as_parts_of_a_text() {
        let mut names = Names::default();
        let all = ["ab", "abc", "bc", "c d", "x", "ab"];
        all.iter().enumerate().for_each(|(i, name)| names.add(name, i));
        for text in ["", "ab", "zabcz", "abd", "bc d", "éab", "aab c", "x"] {
            let found = names.mentions(text);
            for (i, name) in all.iter().enumerate() {
                assert_eq!(found.has(i), text.contains(name), "{name:?} in {text:?}");
            }
        }
    }
}
