//! What a release build can rely on: branches inside of a call that, from there,
//! never go one way.
//!
//! A wrong fact here would remove a check that is needed, so this proves more
//! than `check` does. Nothing is assumed about what the function is given, not
//! even what its contract requires, since code that was not checked can call it
//! too. Memory that it was given has another value each time it is read: a
//! device or another thread may write to it. No contract is relied on either,
//! so all that is called has to be there.

use stemma_core::ast::*;
use stemma_solver::z3::ast::{Ast, Bool};
use stemma_solver::{Answer, Query};

use crate::check::{Options, whole};
use crate::contract::{Contracts, arguments};
use crate::execute::{Branch, Execution, Loops, Unsupported};
use crate::memory::{Memory, never};
use crate::symbols::Symbols;

/// The condition at the end of a block is never `never` when it is reached by
/// these calls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fact {
    /// The calls that lead there from the function, each by its block and the
    /// number of its statement. There is at least one.
    pub path: Vec<(String, usize)>,
    /// The program with the branch.
    pub instance: String,
    pub block: String,
    pub source: u32,
    pub never: bool,
}

#[derive(Debug, Clone, Default)]
pub struct Found {
    pub facts: Vec<Fact>,
    /// The programs that the proofs looked at, the function itself among them.
    /// The facts are only true as long as none of them changes.
    pub relies_on: Vec<String>,
}

/// Finds all facts about the calls in a program. What takes too long to prove
/// is not one.
pub fn facts(
    package: &Package,
    program: &Program,
    options: &Options,
) -> Result<Found, Unsupported> {
    let cannot = |reason| Unsupported { reason, instance: program.instance.clone(), source: None };
    let none = Contracts::new();
    let symbols = Symbols::new(package, whole(package, program, &none));
    let params = program.params.iter().map(|p| (p.name.as_str(), &p.ty, None));
    let args = arguments(&symbols, params).map_err(cannot)?.terms;
    let mut execution = Execution::new(&symbols, &none, options, Loops::Cut);
    execution.wary = true;
    execution.run(program, args, Bool::from_bool(true), Memory::default())?;

    let general = symbols.facts();
    let mut found = Found::default();
    found.relies_on.extend(execution.inlined.iter().map(|i| i.to_string()));
    // What is known only grows from one branch to the next.
    let query = Query::new(&general);
    let mut asserted = 0;
    let mut never_goes = |b: &Branch, way: bool| {
        let taken = &b.ways[usize::from(way)];
        if never(&taken.simplify()) {
            return true;
        }
        assert!(asserted <= b.facts, "the branches are in order");
        execution.facts[asserted..b.facts].iter().for_each(|fact| query.assert(fact));
        asserted = b.facts;
        let confirmed = |query: &Query| {
            !options.cross_check || matches!(query.ask_cvc5(options.limits), Ok(Some(false)))
        };
        let answer = query.with(taken, |query| match query.ask(options.limits) {
            Answer::Unsatisfiable => Some(confirmed(query)),
            Answer::Satisfiable(_) => Some(false),
            Answer::Unknown(_) => None,
        });
        // Z3 has more ways to answer a question that stands alone.
        answer.unwrap_or_else(|| {
            let known = general.iter().chain(&execution.facts[..b.facts]);
            let query = Query::new(known.chain([taken]));
            matches!(query.ask(options.limits), Answer::Unsatisfiable) && confirmed(&query)
        })
    };
    // A block can be looked at more than once, and then all of it counts.
    let mut places: Vec<(&Branch, [bool; 2])> = vec![];
    for b in execution.branches.iter().filter(|b| !b.path.is_empty()) {
        let before = places.iter().position(|(a, _)| a.path == b.path && a.block == b.block);
        let so_far = before.map_or([true, true], |n| places[n].1);
        let never = [false, true].map(|way| so_far[usize::from(way)] && never_goes(b, way));
        match before {
            Some(n) => places[n].1 = never,
            None => places.push((b, never)),
        }
    }
    for (branch, never) in places {
        let never = match never {
            [true, false] => false,
            [false, true] => true,
            // Either it can go both ways, or it is never reached. Then a
            // branch before it says so.
            _ => continue,
        };
        found.facts.push(Fact {
            path: branch.path.clone(),
            instance: branch.instance.clone(),
            block: branch.block.clone(),
            source: branch.source,
            never,
        });
    }
    Ok(found)
}
