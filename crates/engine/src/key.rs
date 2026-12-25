//! The key of a proof: a hash of everything that can change the answer.
//!
//! Where it is hard to tell whether something matters, it is part of the key. A
//! key that is too wide costs time; one that is too narrow gives a wrong answer.

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write;

use sha2::{Digest, Sha256};
use stemma_core::ast::*;
use stemma_core::{FORMAT_VERSION, canonical};
use stemma_solver::z3_version;
use stemma_spec::checked::Contract;

use crate::check::Options;
use crate::contract::Contracts;
use crate::execute::programs_by_view;
use crate::facts::Fact;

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

/// The question that [`crate::check`] answers about a program.
pub fn program(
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
                continue;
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
        for block in &p.blocks {
            let id = block.loop_id.as_deref();
            if let Some(l) = id.and_then(|id| contracts.loops.get(&(name, id))) {
                writeln!(text, "loop {:?}", l.without_places()).unwrap();
                needed.loops.insert((l.instance.clone(), l.id.clone()));
            }
        }
        for statement in p.blocks.iter().flat_map(|b| &b.statements) {
            if let StatementKind::Call { callee: Callee::Direct(callee), .. } = &statement.kind {
                waiting.push(callee);
            }
        }
    }
    (finish(text, package), needed)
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

/// The question that [`crate::contract::examine`] answers about a contract.
pub fn contract(package: &Package, contract: &Contract, options: &Options) -> Hash {
    let mut text = head("contract", package, options);
    promise(&mut text, contract);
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
fn promise(text: &mut String, contract: &Contract) {
    writeln!(text, "{:?}", contract.without_places()).unwrap();
}

/// Adds the types and globals that the text mentions, and those they mention.
fn finish(mut text: String, package: &Package) -> Hash {
    // A name that is written differently inside the text cannot be found there.
    let plain = |name: &str| name.chars().all(|c| !matches!(c, '"' | '\\') && !c.is_control());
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
