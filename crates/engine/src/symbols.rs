//! What is known about the unknowns of a proof, whatever path is taken: the
//! ranges of numbers, the bytes behind pointers, and what sums mean.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::time::Duration;

use num_bigint::BigUint;
use stemma_core::ast::Package;
use stemma_solver::z3::ast::{Ast, Bool, Dynamic, Int};
use stemma_solver::z3::{DeclKind, FuncDecl, Sort};
use stemma_solver::{Answer, Limits, Query};
use stemma_spec::checked::Waits;

use crate::encode::{Encoded, Term, bv};
use crate::memory::{self, Log, Memory, Source};
use crate::pieces::is_small;
use crate::pointer::{Base, Pointer};
use crate::recursive::Uses;
use crate::relevant::Names;
use crate::shared::{Common, Part};
use crate::whole::{Nat, power};

/// In bytes. Each one is a fact in every query.
const LARGEST_GLOBAL: usize = 4096;

pub struct Symbols<'a> {
    pub package: &'a Package,
    /// Whether fixed-width integers are whole numbers instead of bit-vectors.
    pub whole: bool,
    /// How many times each sum is taken apart from its end.
    pub unfold: u32,
    /// True whatever happens. Every query has to include them.
    facts: RefCell<Vec<Bool>>,
    known: RefCell<HashMap<Bool, usize>>,
    /// For each fact, the path on which it was learned, by its number. It is
    /// true on every path, but what it is about may only matter on that one.
    /// This is only said of facts that belong to some matter.
    learned_on: RefCell<Vec<Option<usize>>>,
    /// Which of them only matter for a single place in memory.
    single: RefCell<Vec<bool>>,
    /// Those that say when two claims are the same. There are many, and they only
    /// help where something is about the same bytes as before.
    compared: RefCell<HashSet<Bool>>,
    matters: RefCell<Vec<Matter>>,
    /// Those that are being learned about, the innermost one last.
    current: RefCell<Vec<usize>>,
    paths: RefCell<Vec<Bool>>,
    /// What decided which path was taken.
    turns: RefCell<HashSet<Bool>>,
    /// The path that is followed now.
    path: Cell<Option<usize>>,
    pub(crate) names: Names,
    /// Numbers of bytes that are at most this, by what the function relies on.
    most: RefCell<HashMap<Int, u64>>,
    /// Memory that was there before the function was called.
    pub regions: RefCell<Vec<Rc<Region>>>,
    /// The constants of the package that were asked for, by name.
    globals: RefCell<HashMap<String, Rc<Region>>>,
    /// How many uses of claims about written bytes this is inside of.
    using: Cell<u32>,
    sums: RefCell<HashMap<Int, Rc<FuncDecl>>>,
    /// The upper ends of sums.
    pub counts: RefCell<Vec<Int>>,
    unfolded: RefCell<HashSet<Int>>,
    /// Sums that are not inside of others, to compare them with each other.
    outer: RefCell<Vec<Summed>>,
    /// Definitions that use themselves.
    pub(crate) uses: RefCell<Uses>,
    /// Whether what is said now is about a call. Only then can one sum be
    /// written in two ways.
    pub calling: Cell<bool>,
    /// Set if some value was made arbitrary because it could not be encoded.
    pub approximate: Cell<bool>,
    /// Set once a value depends on what other tasks do.
    pub shared: Cell<bool>,
    /// That they do nothing, which is never known. It helps to find examples.
    pub quiet: Bool,
    /// For conditions that are about no memory.
    pub empty: Memory,
    /// Objects that several tasks use, by number.
    pub(crate) common: RefCell<Vec<Rc<Common>>>,
    /// What the contract claims about wake-ups, in the order it is noted in.
    pub(crate) claimed: RefCell<Vec<Arc<Waits>>>,
    /// Set once it is known which of these there are, and memory has their
    /// positions.
    pub(crate) settled: Cell<bool>,
    /// The place that is looked at now, if it only stands for one where a claim
    /// may be wrong.
    here: RefCell<Option<Int>>,
    pub(crate) seen: crate::memory::Seen,
    /// The claims for which there are such places.
    doubts: RefCell<HashMap<Int, HashSet<Bool>>>,
    /// What was only learned for the sake of such a place.
    doubted: RefCell<HashMap<Bool, Int>>,
    /// Names of numbers that are hard to calculate with.
    defined: RefCell<HashMap<Int, Int>>,
    /// What says which numbers these are. Most questions are easier without it.
    spelled: RefCell<HashSet<Bool>>,
    /// Facts that say what a claim means for one byte, each with the claim.
    used: RefCell<HashMap<Bool, Bool>>,
    /// Those about streams, in the order in which they were learned.
    streamed: RefCell<Vec<Streamed>>,
    /// For claims about streams, what is so if one is wrong: some byte is.
    wrong: RefCell<HashMap<Bool, Streamed>>,
    /// Where a position is in a ring of some size.
    pub(crate) places: OnceCell<FuncDecl>,
    /// Which regions are constants, by their number.
    constants: OnceCell<FuncDecl>,
    next: Cell<u32>,
}

/// How many uses of claims about written bytes can be inside of each other.
const DEEP: u32 = 4;

/// Memory that was there before the function was called. Two of them may be the
/// same one, which nothing here rules out.
pub struct Region {
    pub id: Int,
    pub size: Nat,
    /// Where the pointer that it was made for points to.
    pub start: Nat,
    pub live: Bool,
    pub address: Int,
    /// If it was made for an object: how many bytes there are for sure where it
    /// starts, and what its address is a multiple of. Otherwise 0.
    pub room: u64,
    pub align: u64,
    /// Whether it was found on the way, such as behind the result of a call. It
    /// may well be one that is known already.
    found: bool,
    /// Nothing was ever written here but what a log says.
    empty: bool,
    /// What a constant holds, or nothing.
    constant: Vec<u8>,
    /// Whether it is a constant. A pointer that was given may lead to one.
    pub(crate) lasts: Bool,
    /// Parts of the object that have a value, as offsets from its start.
    filled: Vec<(u64, u64)>,
    /// Memory that the program made, and that pointers in here may point to.
    pub owns: Vec<usize>,
    /// The pointers that were found in it, by their place.
    pointers: RefCell<Vec<(Int, Pointer)>>,
    bytes: FuncDecl,
    written: FuncDecl,
    /// The places whose bytes were asked for, each with what was learned then.
    asked: RefCell<Vec<(Int, usize)>>,
    claims: RefCell<Vec<AllWritten>>,
    /// If these are bytes that a call may have changed: what it left alone.
    pub(crate) carried: OnceCell<Carried>,
    /// The objects that have no byte in common with this one, by the addresses
    /// of their regions here. All of them live as long as the symbols.
    apart: RefCell<Vec<*const Region>>,
    /// Objects that have no byte in common with so many bytes from a place here.
    outside: RefCell<Vec<(*const Region, Int, Int)>>,
    /// Bytes from a place here that have none in common with so many bytes from
    /// a place in another region.
    parted: RefCell<Vec<Parted>>,
}

/// Where the bytes here start, and how many there are, and the same for the
/// others in their region.
type Parted = ((Int, Int), *const Region, (Int, Int));

/// A sum up to a place, with the term for `place!0`.
#[derive(Clone)]
struct Summed {
    count: Int,
    general: Int,
    value: Int,
    calling: bool,
}

/// `holds` exactly if these bytes were all written.
#[derive(Clone)]
struct AllWritten {
    matter: usize,
    holds: Bool,
    from: Int,
    count: Int,
    log: Log,
    /// If they are also a part of a stream.
    part: Option<Part>,
}

/// What a claim says about one byte that is a part of a stream.
#[derive(Clone)]
pub(crate) struct Streamed {
    /// The byte that this was learned for.
    byte: Int,
    of: Rc<Common>,
    /// Which one of the stream it should be.
    pub index: Int,
    /// When the claim says so.
    pub when: Bool,
    pub fact: Bool,
}

/// What a call or other tasks that may change the bytes in a ring do not do to
/// them.
pub(crate) struct Carried {
    /// What was there before.
    pub old: Source,
    pub size: Int,
    /// Those that are not lost, if they were at their places.
    pub part: Part,
    /// Whether all of these are known to be at their places. Then nothing has to
    /// be said about the stream.
    pub all: bool,
}

impl Carried {
    fn says(&self, region: &Region, at: &Int, symbols: &Symbols) {
        // Written in the same way each time, so that nothing is asked twice.
        let there = (&self.old.offset.value + at).simplify();
        let written = memory::written_at(&self.old.region, &there, &self.old.log, symbols);
        let old = memory::byte_at(&self.old.region, &there, &self.old.log, symbols);
        let inside = Bool::and(&[&at.ge(0), &at.lt(&self.size), &written]);
        let still = region.written.apply(&[at]).as_bool().expect("a truth value");
        symbols.learn(inside.implies(&still));
        if self.all {
            let held = Bool::and(&[&inside, &self.part.reaches(at, &self.size)]);
            let same = symbols.byte(region, at).eq(old.expect("a byte"));
            return symbols.learn(held.implies(same));
        }
        let own = self.part.of.byte(&self.part.index(at, &self.size), symbols);
        let held = old.expect("a byte").eq(&own);
        let held = Bool::and(&[&inside, &self.part.reaches(at, &self.size), &held]);
        symbols.learn(held.implies(symbols.byte(region, at).eq(&own)));
    }
}

/// What is known about a region from the start.
#[derive(Default)]
pub struct Known {
    pub room: u64,
    pub align: u64,
    pub filled: Vec<(u64, u64)>,
    pub empty: bool,
    pub found: bool,
    pub constant: Vec<u8>,
}

impl AllWritten {
    fn is(&self, from: &Int, count: &Int, log: &Log) -> bool {
        self.from == *from && self.count == *count && memory::same_log(&self.log, log)
    }

    fn covers(&self, at: &Int) -> Bool {
        let inside = Bool::and(&[&at.ge(&self.from), &at.lt(&self.from + &self.count)]);
        match &self.part {
            None => inside,
            Some(part) => Bool::and(&[&inside, &part.reaches(&(at - &self.from), &self.count)]),
        }
    }

    /// The same place as one in a stream, for a fact that was learned for a byte.
    fn streamed(&self, at: &Int, byte: Int, fact: &Bool) -> Option<Streamed> {
        let part = self.part.as_ref()?;
        Some(Streamed {
            byte,
            of: part.of.clone(),
            index: part.index(&(at - &self.from), &self.count),
            when: Bool::and(&[&self.holds, &self.covers(at)]),
            fact: fact.clone(),
        })
    }

    /// What it says about a place that it covers.
    fn says(&self, region: &Region, at: &Int, symbols: &Symbols) -> Bool {
        let written = memory::written_at(region, at, &self.log, symbols);
        let Some(part) = &self.part else { return written };
        let regions = symbols.regions.borrow().clone();
        let region = regions.iter().find(|r| std::ptr::eq(&***r, region));
        let Some(region) = region.cloned().or_else(|| part.local.clone()) else {
            return written;
        };
        // Bytes always have a value of this kind.
        let byte = memory::byte_at(&region, at, &self.log, symbols).expect("a byte");
        let index = part.index(&(at - &self.from), &self.count);
        Bool::and(&[&written, &byte.eq(part.of.byte(&index, symbols))])
    }
}

impl std::fmt::Debug for Region {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "region {}", self.id)
    }
}

/// What is only learned about once: a claim, or a place in memory.
struct Matter {
    /// Its facts.
    facts: std::ops::Range<usize>,
    /// The path on which it came up, or none if it did on several.
    path: Option<usize>,
    /// Older ones that its facts are about too.
    uses: Vec<usize>,
}

impl<'a> Symbols<'a> {
    pub fn new(package: &'a Package, whole: bool) -> Self {
        Symbols {
            package,
            whole,
            unfold: 2,
            facts: RefCell::default(),
            known: RefCell::default(),
            learned_on: RefCell::default(),
            single: RefCell::default(),
            compared: RefCell::default(),
            matters: RefCell::default(),
            current: RefCell::default(),
            paths: RefCell::default(),
            turns: RefCell::default(),
            path: Cell::default(),
            regions: RefCell::default(),
            globals: RefCell::default(),
            using: Cell::new(0),
            names: Names::default(),
            most: RefCell::default(),
            sums: RefCell::default(),
            counts: RefCell::default(),
            unfolded: RefCell::default(),
            outer: RefCell::default(),
            uses: RefCell::default(),
            calling: Cell::new(false),
            approximate: Cell::new(false),
            shared: Cell::new(false),
            quiet: Bool::fresh_const("quiet"),
            empty: Memory::default(),
            common: RefCell::default(),
            claimed: RefCell::default(),
            settled: Cell::new(false),
            here: RefCell::default(),
            seen: Default::default(),
            doubts: RefCell::default(),
            doubted: RefCell::default(),
            defined: RefCell::default(),
            spelled: RefCell::default(),
            used: RefCell::default(),
            streamed: RefCell::default(),
            wrong: RefCell::default(),
            places: OnceCell::new(),
            constants: OnceCell::new(),
            next: Cell::new(0),
        }
    }

    pub fn facts(&self) -> Vec<Bool> {
        self.facts.borrow().clone()
    }

    /// How many facts there are so far. Later ones are about later terms.
    pub fn learned(&self) -> usize {
        self.facts.borrow().len()
    }

    pub fn learn(&self, fact: Bool) {
        let here = self.here.borrow().clone();
        let mut known = self.known.borrow_mut();
        let single = !self.current.borrow().is_empty();
        let path = self.path.get().filter(|_| single);
        if let Some(n) = known.get(&fact) {
            if here.is_none() {
                self.doubted.borrow_mut().remove(&fact);
            }
            let on = &mut self.learned_on.borrow_mut()[*n];
            *on = on.filter(|on| Some(*on) == path);
            self.single.borrow_mut()[*n] &= single;
            return;
        }
        if let Some(here) = here {
            self.doubted.borrow_mut().insert(fact.clone(), here);
        }
        let mut facts = self.facts.borrow_mut();
        known.insert(fact.clone(), facts.len());
        facts.push(fact);
        self.learned_on.borrow_mut().push(path);
        self.single.borrow_mut().push(single);
    }

    /// Learns something that is not about the matter at hand alone.
    fn learn_for_all(&self, facts: impl IntoIterator<Item = Bool>) {
        let current = self.current.take();
        facts.into_iter().for_each(|fact| self.learn(fact));
        self.current.replace(current);
    }

    /// Learns about something new, and says its number.
    pub(crate) fn learn_about<T>(&self, say: impl FnOnce(usize) -> T) -> T {
        let from = self.learned();
        let n = self.matters.borrow().len();
        let matter = Matter { facts: from..from, path: self.path.get(), uses: vec![] };
        self.matters.borrow_mut().push(matter);
        self.also_uses(n);
        self.current.borrow_mut().push(n);
        let said = say(n);
        self.current.borrow_mut().pop();
        self.matters.borrow_mut()[n].facts.end = self.learned();
        said
    }

    fn also_uses(&self, n: usize) {
        if let Some(outer) = self.current.borrow().last() {
            self.matters.borrow_mut()[*outer].uses.push(n);
        }
    }

    /// Something that is known already has come up again, maybe on another path.
    pub(crate) fn learn_again(&self, n: usize) {
        self.also_uses(n);
        let mut matters = self.matters.borrow_mut();
        let mut on = self.learned_on.borrow_mut();
        let mut waiting = vec![n];
        while let Some(n) = waiting.pop() {
            let matter = &mut matters[n];
            if matter.path.is_none() || matter.path == self.path.get() {
                continue;
            }
            matter.path = None;
            on[matter.facts.clone()].fill(None);
            waiting.extend(&matter.uses);
        }
    }

    /// What is learned from now on is about this path, or about any.
    pub(crate) fn follow(&self, when: Option<&Bool>) {
        self.path.set(when.map(|when| {
            let mut paths = self.paths.borrow_mut();
            if paths.last() != Some(when) {
                paths.push(when.clone());
                self.turns.borrow_mut().extend(atoms(when));
            }
            paths.len() - 1
        }));
    }

    /// The first facts, without those that were learned on a path that cannot be
    /// taken if all of this is so, and maybe without those that only matter for a
    /// `single` place in memory, or that say when claims are the same (`compared`).
    pub(crate) fn facts_for(
        &self,
        count: usize,
        said: &[Bool],
        single: bool,
        compared: bool,
    ) -> Vec<Bool> {
        let mut settled = Settled::default();
        let possible = settled.add(said);
        let excluded = |path: &Bool| possible && !settled.clone().add(std::slice::from_ref(path));
        let others: Vec<bool> = self.paths.borrow().iter().map(excluded).collect();
        let (facts, on) = (self.facts.borrow(), self.learned_on.borrow());
        let is_single = self.single.borrow();
        let compares = self.compared.borrow();
        let fits = |n: &usize| {
            (single || !is_single[*n])
                && (compared || !compares.contains(&facts[*n]))
                && on[*n].is_none_or(|path| !others[path])
        };
        (0..count).filter(fits).map(|n| facts[n].clone()).collect()
    }

    /// The turn that most values in these depend on, if they do not already say
    /// how it was taken.
    pub(crate) fn turn(&self, all: &[Bool]) -> Option<Bool> {
        let mut settled = Settled::default();
        if !settled.add(all) {
            return None;
        }
        let mut clear = Clear::new(&settled.these);
        let turns = self.turns.borrow();
        let mut seen = HashSet::new();
        // In the order in which they are found, so that it is the same each time.
        let mut found: Vec<(Bool, usize)> = vec![];
        let mut place = HashMap::new();
        let mut waiting: Vec<Dynamic> = all.iter().map(|b| Dynamic::from_ast(b)).collect();
        while let Some(term) = waiting.pop() {
            if !seen.insert(term.clone()) {
                continue;
            }
            let children = term.children();
            if term.safe_decl().is_ok_and(|d| d.kind() == DeclKind::Ite)
                && let Some(condition) = children[0].as_bool()
                && clear.is_known(&condition).is_none()
            {
                let mut inside = vec![condition];
                while let Some(b) = inside.pop() {
                    match b.safe_decl().map(|d| d.kind()) {
                        Ok(DeclKind::And | DeclKind::Or | DeclKind::Not) => {
                            inside.extend(truths_in(&b));
                        }
                        _ if turns.contains(&b) && clear.is_known(&b).is_none() => {
                            let n = *place.entry(b.clone()).or_insert_with(|| {
                                found.push((b, 0));
                                found.len() - 1
                            });
                            found[n].1 += 1;
                        }
                        _ => {}
                    }
                }
            }
            waiting.extend(children);
        }
        let most = found.iter().map(|(_, n)| *n).max()?;
        found.into_iter().find(|(_, n)| *n == most).map(|(turn, _)| turn)
    }

    /// The place that what is learned now is about, if it may only be there for
    /// some claims.
    pub(crate) fn doubt(&self) -> Option<Int> {
        self.here.borrow().clone()
    }

    /// Says something about a place, which may only be there for some claims.
    fn at_place(&self, at: &Int, say: impl FnOnce()) {
        let doubtful = self.doubts.borrow().contains_key(at);
        let before = self.here.replace(doubtful.then(|| at.clone()));
        say();
        self.here.replace(before);
    }

    /// Whether one of these is a claim that may be wrong at some place.
    pub(crate) fn are_doubted(&self, claims: &HashSet<Bool>) -> bool {
        self.doubts.borrow().values().any(|of| !of.is_disjoint(claims))
    }

    /// Whether a fact is about a place where some claim may be wrong, and none
    /// of these is that claim. Then it does not help to prove them.
    pub(crate) fn is_beside(&self, fact: &Bool, claims: &HashSet<Bool>) -> bool {
        let (doubted, doubts) = (self.doubted.borrow(), self.doubts.borrow());
        let of = doubted.get(fact).and_then(|at| doubts.get(at));
        of.is_some_and(|of| of.is_disjoint(claims))
    }

    /// What is known about the byte that is wrong if the last one of these claims
    /// is, and what other claims say about the same byte of the same stream.
    pub(crate) fn same_byte(
        &self,
        claims: &HashSet<Bool>,
        facts: &[Bool],
    ) -> Option<(Streamed, Vec<Streamed>)> {
        let facts: HashMap<&Bool, usize> = facts.iter().enumerate().map(|(n, f)| (f, n)).collect();
        let wrong = self.wrong.borrow();
        let known = claims.iter().filter_map(|c| wrong.get(c));
        let (_, wrong) =
            known.filter_map(|w| Some((facts.get(&w.fact)?, w))).max_by_key(|k| k.0)?;
        let others = self.streamed.borrow();
        let same = |o: &&Streamed| {
            o.byte == wrong.byte && Rc::ptr_eq(&o.of, &wrong.of) && facts.contains_key(&o.fact)
        };
        // What the claim itself would say is of no use.
        let own = |o: &&Streamed| o.when != wrong.when;
        let others: Vec<Streamed> = others.iter().filter(same).filter(own).cloned().collect();
        (!others.is_empty()).then(|| (wrong.clone(), others))
    }

    /// A name for a number that some bytes are, if they are in an object that
    /// several tasks use. Sums with large factors are hard to calculate with.
    pub(crate) fn named(&self, region: &Region, value: Int, width: u32) -> Int {
        let of = |c: &Rc<Common>| matches!(&c.base, Base::Given(r) if std::ptr::eq(Rc::as_ptr(r), region));
        if width == 8 || !self.common.borrow().iter().any(of) {
            return value;
        }
        let name = self.define("field", value);
        self.learn_for_all([name.ge(0), name.lt(crate::whole::power(width))]);
        name
    }

    /// A name for a number that is hard to calculate with, in proofs about what
    /// several tasks use. What else is known about it is for the caller to say.
    pub(crate) fn define(&self, what: &str, value: Int) -> Int {
        if self.common.borrow().is_empty() {
            return value;
        }
        if let Some(name) = self.defined.borrow().get(&value) {
            return name.clone();
        }
        let name = Int::fresh_const(what);
        let is = name.eq(&value);
        self.spelled.borrow_mut().insert(is.clone());
        self.learn_for_all([is]);
        self.defined.borrow_mut().insert(value, name.clone());
        name
    }

    /// Leaves out what claims say about single bytes, if nothing else says
    /// anything about those claims. They could just as well be wrong then.
    pub(crate) fn without_idle(&self, facts: Vec<Bool>, said: &[&Bool]) -> Vec<Bool> {
        let used = self.used.borrow();
        let (uses, others): (Vec<Bool>, Vec<Bool>) =
            facts.iter().cloned().partition(|f| used.contains_key(f));
        let mut live = self.names.truths(others.iter().chain(said.iter().copied()));
        let mut waiting = uses;
        loop {
            let (new, idle): (Vec<Bool>, Vec<Bool>) =
                waiting.into_iter().partition(|f| live.contains(&used[f]));
            if new.is_empty() {
                let idle: HashSet<Bool> = idle.into_iter().collect();
                return facts.into_iter().filter(|f| !idle.contains(f)).collect();
            }
            live.extend(self.names.truths(new.iter()));
            waiting = idle;
        }
    }

    /// Whether a fact only says what a name was given to. Leaving it out can
    /// only keep something from being proved.
    pub(crate) fn spells(&self, fact: &Bool) -> bool {
        self.spelled.borrow().contains(fact)
    }

    pub(crate) fn name(&self, what: &str) -> String {
        let n = self.next.get();
        self.next.set(n + 1);
        format!("{what}!{n}")
    }

    pub fn bits(&self, width: u32, value: &BigUint) -> Term {
        if self.whole { Term::Nat(Nat::constant(width, value)) } else { Term::Bv(bv(width, value)) }
    }

    /// An unknown number, only for the encoding as whole numbers.
    pub fn nat(&self, name: &str, width: u32) -> Nat {
        let value = Int::fresh_const(name);
        self.learn(value.ge(0));
        self.learn(value.lt(power(width)));
        Nat::new(width, value)
    }

    pub fn arbitrary(&self, width: u32) -> Term {
        self.approximate.set(true);
        Term::Nat(self.nat("arbitrary", width))
    }

    /// An unknown region.
    pub fn region(&self, name: &str) -> Rc<Region> {
        let found = self.settled.get();
        self.region_of(name, Known { found, ..Known::default() })
    }

    /// The region that a given object is in. It may be larger than the object.
    pub fn region_of(&self, name: &str, known: Known) -> Rc<Region> {
        // It ends inside of its region, so nothing up to there wraps around.
        let start = self.nat(name, 64).with_spare(known.room);
        let live = match known.room {
            0 => Bool::fresh_const(name),
            _ => Bool::from_bool(true),
        };
        let region = self.new_region(name, start, live, known, vec![]);
        if region.room > 0 {
            let end = &region.start.value + Int::from_u64(region.room);
            self.learn(end.le(&region.size.value));
        }
        if region.align > 0 {
            let first = (&region.address + &region.start.value).modulo(power(64));
            self.learn(first.modulo(Int::from_u64(region.align)).eq(Int::from_i64(0)));
        }
        self.enter(&region);
        region
    }

    /// The constant of this name. A pointer that was given may lead there too.
    pub fn global(&self, name: &str) -> Encoded<Pointer> {
        let known = self.globals.borrow().get(name).cloned();
        let region = match known {
            Some(region) => region,
            None => self.new_global(name)?,
        };
        Ok(Pointer::to(Base::Given(region)))
    }

    /// Whether the region with this id is a constant.
    fn is_constant(&self, id: &Int) -> Bool {
        let name = || FuncDecl::new(self.name("constant"), &[&Sort::int()], &Sort::bool());
        let constants = self.constants.get_or_init(name);
        constants.apply(&[id]).as_bool().expect("a truth value")
    }

    fn new_global(&self, name: &str) -> Encoded<Rc<Region>> {
        let global = self.package.globals.iter().find(|g| g.name == name).expect("validated");
        let bytes = global.constant.as_ref().ok_or("a global that is not constant")?;
        if bytes.len() > LARGEST_GLOBAL {
            return Err("a constant that is so large".into());
        }
        let known = Known {
            room: global.size,
            align: global.align,
            filled: vec![(0, global.size)],
            empty: false,
            found: false,
            constant: bytes.clone(),
        };
        let start = Nat::constant(64, &BigUint::ZERO);
        let region = self.new_region("global", start, Bool::from_bool(true), known, vec![]);
        self.learn(region.size.value.eq(Int::from_u64(global.size)));
        let by = Int::from_u64(global.align);
        self.learn(region.address.modulo(by).eq(Int::from_i64(0)));
        for (at, byte) in bytes.iter().enumerate() {
            let here = self.byte(&region, &Int::from_u64(at as u64));
            self.learn(here.eq(Int::from_u64(u64::from(*byte))));
        }
        self.enter(&region);
        self.learn_for_all([region.lasts.clone()]);
        // An object that is larger than all of the constant is no part of it.
        // Nothing that is written to it has to do with the constant then.
        for other in self.regions.borrow().iter().filter(|r| r.room > global.size) {
            self.learn_for_all([region.id.eq(&other.id).not()]);
            region.apart.borrow_mut().push(Rc::as_ptr(other));
            other.apart.borrow_mut().push(Rc::as_ptr(&region));
        }
        self.globals.borrow_mut().insert(name.into(), region.clone());
        Ok(region)
    }

    /// Says how it is related to those that are known.
    fn enter(&self, region: &Rc<Region>) {
        for other in self.regions.borrow().iter() {
            let same = Bool::and(&[
                &region.size.value.eq(&other.size.value),
                &region.address.eq(&other.address),
                &region.live.eq(&other.live),
            ]);
            self.learn(region.id.eq(&other.id).implies(&same));
        }
        self.regions.borrow_mut().push(region.clone());
    }

    /// What an object may be after a call has changed it. No pointer leads
    /// here: this only stands for contents.
    pub fn contents(&self, name: &str, size: u64, owns: Vec<usize>) -> Rc<Region> {
        self.contents_of(name, Known { room: size, ..Known::default() }, owns)
    }

    /// The place for an object that nothing has been written to yet.
    pub fn nothing(&self, size: u64, owns: Vec<usize>) -> Rc<Region> {
        self.contents_of("local", Known { room: size, empty: true, ..Known::default() }, owns)
    }

    fn contents_of(&self, name: &str, known: Known, owns: Vec<usize>) -> Rc<Region> {
        let size = known.room;
        let start = Nat::constant(64, &BigUint::ZERO);
        let region = self.new_region(name, start, Bool::from_bool(true), known, owns);
        self.learn(region.size.value.eq(Int::from_u64(size)));
        region
    }

    /// A place with so many bytes, about which nothing else is known.
    pub fn anything(&self, count: &Nat) -> Encoded<Pointer> {
        let size = count.known.as_ref().and_then(|n| u64::try_from(n).ok());
        let size = size.ok_or("a number of bytes to copy that is not constant")?;
        let known = Known { room: size, filled: vec![(0, size)], ..Known::default() };
        let region = self.region_of("shared", known);
        let mut pointer = Pointer::to(Base::Given(region.clone()));
        pointer.ways[0].offset = region.start.clone();
        Ok(pointer)
    }

    fn new_region(
        &self,
        name: &str,
        start: Nat,
        live: Bool,
        known: Known,
        owns: Vec<usize>,
    ) -> Rc<Region> {
        let int = Sort::int();
        let part = |what: &str| self.name(&format!("{name}.{what}"));
        let id = Int::fresh_const(name);
        let region = Rc::new(Region {
            lasts: self.is_constant(&id),
            id,
            size: self.nat(name, 64),
            start,
            live,
            address: Int::fresh_const(name),
            room: known.room,
            align: known.align,
            filled: known.filled,
            found: known.found,
            empty: known.empty,
            constant: known.constant,
            owns,
            pointers: RefCell::default(),
            bytes: FuncDecl::new(part("bytes"), &[&int], &int),
            written: FuncDecl::new(part("written"), &[&int], &Sort::bool()),
            asked: RefCell::default(),
            claims: RefCell::default(),
            carried: OnceCell::new(),
            apart: RefCell::default(),
            outside: RefCell::default(),
            parted: RefCell::default(),
        });
        self.learn(region.id.ge(1));
        self.learn(region.address.ge(1));
        self.learn(region.address.lt(power(64)));
        region
    }

    /// The bytes of a constant, if it is known which they are.
    pub fn constant<'r>(&self, region: &'r Region, at: &Nat, count: u64) -> Option<&'r [u8]> {
        let from = usize::try_from(at.known.as_ref()?).ok()?;
        region.constant.get(from..from.checked_add(usize::try_from(count).ok()?)?)
    }

    /// The pointer at a place, if nothing else was written there.
    pub fn pointer(&self, region: &Region, at: &Int) -> Pointer {
        let known = region.pointers.borrow().iter().find(|(a, _)| a == at).map(|(_, p)| p.clone());
        known.unwrap_or_else(|| {
            let pointer = Pointer::fresh_or_own("pointer", &region.owns, self);
            region.pointers.borrow_mut().push((at.clone(), pointer.clone()));
            pointer
        })
    }

    /// Conditions for small examples, the smallest first. They leave no part of a
    /// sum or definition unknown, which is the most common reason for a wrong one.
    pub fn small(&self) -> Vec<Vec<Bool>> {
        let regions = self.regions.borrow();
        let counts = self.counts.borrow();
        let open = &self.uses.borrow().open;
        if regions.is_empty() && counts.is_empty() && open.is_empty() {
            return vec![];
        }
        let limited = |size: u64, first: bool| {
            let whole = regions.iter().flat_map(|r| {
                let size = if r.room > 0 { r.room } else { size };
                let start = match first {
                    true => r.start.value.eq(Int::from_i64(0)),
                    false => r.start.value.le(size),
                };
                [r.size.value.le(size), start, r.live.clone()]
            });
            // What is the same region also has the same contents.
            let pairs = regions.iter().enumerate().flat_map(|(i, a)| {
                regions[..i].iter().map(move |b| {
                    let places = (0..size.max(a.room).max(b.room).min(64)).map(Int::from_u64);
                    let same: Vec<Bool> = places
                        .flat_map(|at| {
                            let byte = a.bytes.apply(&[&at]).eq(b.bytes.apply(&[&at]));
                            [byte, a.written.apply(&[&at]).eq(b.written.apply(&[&at]))]
                        })
                        .collect();
                    a.id.eq(&b.id).implies(Bool::and(&same))
                })
            });
            let counts = counts.iter().map(|n| n.le(self.unfold));
            whole.chain(counts).chain(open.iter().map(|b| b.not())).chain(pairs).collect()
        };
        // Two pointers into one region cannot both lead to its first byte.
        vec![limited(8, true), limited(64, true), limited(64, false)]
    }

    pub fn byte(&self, region: &Region, at: &Int) -> Int {
        let byte = region.bytes.apply(&[at]).as_int().expect("an integer");
        self.learn(Bool::and(&[byte.ge(0), byte.le(255)]));
        byte
    }

    pub fn written(&self, region: &Region, at: &Int) -> Bool {
        if region.empty {
            return Bool::from_bool(false);
        }
        let written = region.written.apply(&[at]).as_bool().expect("a truth value");
        let known = region.asked.borrow().iter().find(|(a, _)| a == at).map(|(_, n)| *n);
        let new = known.is_none();
        match self.here.borrow().as_ref() {
            None => {
                self.doubts.borrow_mut().remove(at);
            }
            Some(here) if here != at => {
                let mut doubts = self.doubts.borrow_mut();
                let of = doubts.get(here).cloned().unwrap_or_default();
                if new || doubts.contains_key(at) {
                    doubts.entry(at.clone()).or_default().extend(of);
                }
            }
            Some(_) => {}
        }
        // A claim about copied bytes asks about the place that they came from,
        // which can go on forever. Whatever is left out here is only missing.
        match known {
            Some(matter) => self.learn_again(matter),
            None if self.using.get() < DEEP => self.learn_about(|matter| {
                region.asked.borrow_mut().push((at.clone(), matter));
                self.look_at(region, at, &written);
            }),
            None => {}
        }
        written
    }

    /// Says all that is known about whether a byte of a region was written.
    fn look_at(&self, region: &Region, at: &Int, written: &Bool) {
        let here = region.filled.iter().map(|(from, size)| {
            let (from, end) = (region.start.further(*from), region.start.further(from + size));
            Bool::and(&[&at.ge(&from), &at.lt(&end)])
        });
        let here: Vec<Bool> = here.collect();
        if !here.is_empty() {
            let filled = Bool::or(&here).implies(written);
            // A field of an object is not just any place.
            let far = (at - &region.start.value).simplify();
            match far.as_i64() {
                Some(_) => self.learn_for_all([filled]),
                None => self.learn(filled),
            }
        }
        let claims = region.claims.borrow().clone();
        for claim in &claims {
            self.use_claim(region, claim, at);
        }
        if region.found {
            // What is known of a stream may be known of this place, by another
            // pointer that was found.
            let regions = self.regions.borrow().clone();
            let holds =
                |r: &&Rc<Region>| r.found && r.claims.borrow().iter().any(|c| c.part.is_some());
            for other in regions.iter().filter(holds) {
                self.written(other, at);
            }
        }
        if let Some(carried) = region.carried.get() {
            self.at_place(at, || {
                self.using.set(self.using.get() + 1);
                carried.says(region, at, self);
                self.using.set(self.using.get() - 1);
            });
        }
    }

    fn use_claim(&self, region: &Region, claim: &AllWritten, at: &Int) {
        if let (Some(at), Some(from), Some(count)) =
            (at.as_u64(), claim.from.as_u64(), claim.count.as_u64())
            && !(from..from.saturating_add(count)).contains(&at)
        {
            return;
        }
        // In an object, it is often clear from how far they are apart.
        if claim.count.as_u64().is_some()
            && is_small(at)
            && is_small(&claim.from)
            && claim.covers(at).simplify().as_bool() == Some(false)
        {
            return;
        }
        self.at_place(at, || {
            self.using.set(self.using.get() + 1);
            let written = claim.says(region, at, self);
            self.using.set(self.using.get() - 1);
            let fact = Bool::and(&[&claim.holds, &claim.covers(at)]).implies(&written);
            self.used.borrow_mut().insert(fact.clone(), claim.holds.clone());
            let byte = self.doubt().unwrap_or_else(|| at.clone());
            self.streamed.borrow_mut().extend(claim.streamed(at, byte, &fact));
            self.learn(fact);
        });
    }

    /// The most that a number of bytes can be, if that is known.
    pub fn most(&self, count: &Int) -> Option<u64> {
        count.as_u64().or_else(|| self.most.borrow().get(count).copied()).or_else(|| {
            // One number or another.
            let is_choice = count.safe_decl().is_ok_and(|d| d.kind() == DeclKind::Ite);
            let sides = is_choice.then(|| count.children().into_iter().skip(1))?;
            sides.map(|side| side.as_int()?.as_u64()).try_fold(0, |a, b| Some(a.max(b?)))
        })
    }

    /// Finds out which of the given objects have no byte in common, so that this
    /// need not be asked again for each byte that is read after a write.
    pub fn separate(&self, facts: &[Bool], limits: Limits, cross_check: bool) {
        let limits = Limits { time: limits.time.min(Duration::from_secs(1)), ..limits };
        let general = self.facts();
        let query = Query::new(general.iter().chain(facts));
        let regions = self.regions.borrow();
        // Whether so many bytes from a place are surely no part of the object.
        let apart = |object: &Region, region: &Region, from: &Int, end: &Int| {
            let common = Bool::and(&[
                &object.id.eq(&region.id),
                &object.start.value.lt(end),
                &from.lt(object.start.further(object.room)),
                &from.lt(end),
            ]);
            let agrees = |q: &Query| matches!(q.ask_cvc5(limits), Ok(Some(false)));
            query.with(&common, |q| matches!(q.ask(limits), Answer::Unsatisfiable))
                && (!cross_check || query.with(&common, agrees))
        };
        let objects: Vec<&Rc<Region>> = regions.iter().filter(|r| r.room > 0).collect();
        for (i, a) in objects.iter().enumerate() {
            for b in &objects[..i] {
                if apart(a, b, &b.start.value, &b.start.further(b.room)) {
                    a.apart.borrow_mut().push(Rc::as_ptr(b));
                    b.apart.borrow_mut().push(Rc::as_ptr(a));
                }
            }
            for region in regions.iter().filter(|r| r.room == 0) {
                for claim in region.claims.borrow().iter() {
                    if apart(a, region, &claim.from, &(&claim.from + &claim.count)) {
                        let bytes = (Rc::as_ptr(a), claim.from.clone(), claim.count.clone());
                        region.outside.borrow_mut().push(bytes);
                    }
                }
            }
        }
        // Whether two ranges of bytes surely have none in common.
        let parted = |a: &Region, (f, m): &(Int, Int), b: &Region, (g, n): &(Int, Int)| {
            let common =
                Bool::and(&[&a.id.eq(&b.id), &m.gt(0), &n.gt(0), &f.lt(g + n), &g.lt(f + m)]);
            let agrees = |q: &Query| matches!(q.ask_cvc5(limits), Ok(Some(false)));
            query.with(&common, |q| matches!(q.ask(limits), Answer::Unsatisfiable))
                && (!cross_check || query.with(&common, agrees))
        };
        if self.common.borrow().is_empty() {
            return;
        }
        let ranges = regions.iter().flat_map(|r| r.ranges().into_iter().map(move |n| (r, n)));
        let ranges: Vec<_> = ranges.collect();
        for (i, (a, x)) in ranges.iter().enumerate() {
            for (b, y) in ranges[..i].iter().filter(|(b, _)| !Rc::ptr_eq(a, b)) {
                if parted(a, x, b, y) {
                    a.parted.borrow_mut().push((x.clone(), Rc::as_ptr(b), y.clone()));
                    b.parted.borrow_mut().push((y.clone(), Rc::as_ptr(a), x.clone()));
                }
            }
        }
    }

    /// Finds out how many bytes there can be at most where the function relies
    /// on them. Most writes to other fields then have nothing to do with them.
    pub fn limit(&self, facts: &[Bool], limits: Limits, cross_check: bool) {
        /// More than this is as good as anything.
        const LARGE: u64 = 1 << 16;
        let limits = Limits { time: limits.time.min(Duration::from_millis(300)), ..limits };
        let general = self.facts();
        let query = Query::new(general.iter().chain(facts));
        for region in self.regions.borrow().iter() {
            let claims = region.claims.borrow();
            let open = |c: &&AllWritten| c.count.as_u64().is_none() && c.part.is_none();
            for claim in claims.iter().filter(open) {
                let within = |most: u64| {
                    let more = claim.count.gt(Int::from_u64(most));
                    query.with(&more, |q| matches!(q.ask(limits), Answer::Unsatisfiable))
                };
                if self.most.borrow().contains_key(&claim.count) || !within(LARGE) {
                    continue;
                }
                let (mut low, mut high) = (0, LARGE);
                while low < high {
                    let middle = low.midpoint(high);
                    if within(middle) {
                        high = middle;
                    } else {
                        low = middle + 1;
                    }
                }
                let more = claim.count.gt(Int::from_u64(high));
                let agrees = |q: &Query| matches!(q.ask_cvc5(limits), Ok(Some(false)));
                if !cross_check || query.with(&more, agrees) {
                    self.most.borrow_mut().insert(claim.count.clone(), high);
                }
            }
        }
    }

    /// Whether these bytes have been written, going by the log. Nothing is said with quantifiers,
    /// since solvers answer them badly: if it holds, it is used for each byte
    /// that is asked about, and if not, there is one that was not written.
    pub fn all_written(&self, region: &Region, from: &Int, count: &Int, log: &Log) -> Bool {
        self.all_are(region, from, count, log, None)
    }

    /// The same, and whether they are a part of a stream.
    pub(crate) fn all_are(
        &self,
        region: &Region,
        from: &Int,
        count: &Int,
        log: &Log,
        part: Option<Part>,
    ) -> Bool {
        let same = |c: &&AllWritten| c.is(from, count, log) && c.part == part;
        if let Some(claim) = region.claims.borrow().iter().find(same) {
            self.learn_again(claim.matter);
            return claim.holds.clone();
        }
        self.learn_about(|matter| self.claim_all(region, matter, (from, count), log, part))
    }

    fn claim_all(
        &self,
        region: &Region,
        matter: usize,
        (from, count): (&Int, &Int),
        log: &Log,
        part: Option<Part>,
    ) -> Bool {
        let claim = AllWritten {
            matter,
            part,
            holds: Bool::fresh_const("written"),
            from: from.clone(),
            count: count.clone(),
            log: log.clone(),
        };
        let asked = region.asked.borrow().clone();
        for (at, _) in &asked {
            self.use_claim(region, &claim, at);
        }
        self.compare_claims(region, &claim);
        region.claims.borrow_mut().push(claim.clone());
        let missing = Int::fresh_const("missing");
        let mut of = HashSet::from([claim.holds.clone()]);
        if let Some(here) = self.here.borrow().as_ref() {
            of.extend(self.doubts.borrow().get(here).cloned().unwrap_or_default());
        }
        self.doubts.borrow_mut().insert(missing.clone(), of);
        self.at_place(&missing, || {
            let written = claim.says(region, &missing, self);
            let absent = Bool::and(&[&claim.covers(&missing), &written.not()]);
            let fact = Bool::or(&[&claim.holds, &absent]);
            if let Some(wrong) = claim.streamed(&missing, missing.clone(), &fact) {
                self.wrong.borrow_mut().insert(claim.holds.clone(), wrong);
            }
            self.learn(fact);
            // Other claims have to say something about this place too.
            self.written(region, &missing);
        });
        claim.holds
    }

    /// Two claims about the same memory say the same if they are about the same
    /// bytes and the same writes came before them. The numbers of those can be written in several ways,
    /// and it is easier to see that they are equal than to look at each byte.
    fn compare_claims(&self, region: &Region, claim: &AllWritten) {
        let here = self.here.replace(None);
        for other in region.claims.borrow().iter() {
            let logs = (&other.log, &claim.log);
            let Some(needs) = memory::when_same(region, (&claim.from, &claim.count), logs) else {
                continue;
            };
            let mut numbers = vec![(&other.from, &claim.from), (&other.count, &claim.count)];
            match (&other.part, &claim.part) {
                (None, None) => {}
                (Some(a), Some(b)) if Rc::ptr_eq(&a.of, &b.of) => {
                    numbers.extend([(&a.from, &b.from), (&a.to, &b.to)]);
                    match (&a.place, &b.place) {
                        (None, None) => {}
                        (Some(a), Some(b)) => numbers.push((a, b)),
                        _ => continue,
                    }
                }
                _ => continue,
            }
            let differ = numbers.into_iter().filter(|(a, b)| a != b).map(|(a, b)| a.eq(b).not());
            let mut all: Vec<Bool> = differ.chain(needs.iter().map(|n| n.not())).collect();
            all.push(other.holds.eq(&claim.holds));
            let fact = Bool::or(&all);
            self.compared.borrow_mut().insert(fact.clone());
            self.learn_for_all([fact]);
        }
        self.here.replace(here);
    }

    /// What stands for whether these bytes have been written, if it was asked
    /// before.
    pub fn claimed(&self, region: &Region, from: &Int, count: &Int, log: &Log) -> Option<Bool> {
        let known = region.claims.borrow();
        let same = |c: &&AllWritten| c.is(from, count, log) && c.part.is_none();
        known.iter().find(same).map(|c| c.holds.clone())
    }

    /// The sum of `term(0)`, `term(1)`, … up to `term(count - 1)`. `general` is
    /// the term for an unknown place, the same one for equal sums.
    pub fn sum(
        &self,
        count: &Int,
        general: &Int,
        depth: usize,
        never_negative: bool,
        term: &dyn Fn(&Int) -> Result<Int, String>,
    ) -> Result<Int, String> {
        let known = self.sums.borrow().get(general).cloned();
        let function = known.unwrap_or_else(|| {
            let function = FuncDecl::new(self.name("sum"), &[&Sort::int()], &Sort::int());
            let function = Rc::new(function);
            self.sums.borrow_mut().insert(general.clone(), function.clone());
            let zero = Int::from_i64(0);
            self.learn(function.apply(&[&zero]).as_int().expect("an integer").eq(&zero));
            function
        });
        let at = |n: &Int| function.apply(&[n]).as_int().expect("an integer");
        self.counts.borrow_mut().push(count.clone());
        let mut n = count.clone();
        for _ in 0..self.unfold {
            let whole = at(&n);
            let before = (&n - 1).simplify();
            if !self.unfolded.borrow_mut().insert(whole.clone()) {
                n = before;
                continue;
            }
            let more = at(&before) + term(&before)?;
            self.learn(whole.eq(n.le(0).ite(&Int::from_i64(0), &more)));
            if never_negative {
                self.learn(whole.ge(0));
                self.learn(at(&before).ge(0));
            }
            n = before;
        }
        let value = at(count);
        if depth == 0 {
            self.compare(count, general, &value);
        }
        Ok(value)
    }

    /// Two sums are equal if they have as many terms and all of them are equal.
    /// Said without quantifiers: if the sums differ, some two terms do.
    fn compare(&self, count: &Int, general: &Int, value: &Int) {
        let calling = self.calling.get();
        let this = Summed {
            count: count.clone(),
            general: general.clone(),
            value: value.clone(),
            calling,
        };
        let others = self.outer.borrow().clone();
        if others.iter().any(|o| o.value == this.value && (o.calling || !calling)) {
            return;
        }
        for other in others.iter().filter(|o| (o.calling || calling) && o.general != this.general) {
            let place = Int::fresh_const("differs");
            let bound = Int::new_const("place!0");
            let term = |sum: &Summed| sum.general.substitute(&[(&bound, &place)]);
            let differs =
                Bool::and(&[&place.ge(0), &place.lt(count), &term(&this).eq(term(other)).not()]);
            let same = this.value.eq(&other.value);
            self.learn(this.count.eq(&other.count).implies(Bool::or(&[&same, &differs])));
        }
        self.outer.borrow_mut().push(this);
    }
}

/// What has to be true, or not true, for something to hold.
#[derive(Clone, Default)]
struct Settled {
    /// Whether these hold.
    these: HashMap<Bool, bool>,
    /// One of these has to be as it says.
    open: Vec<Vec<(Bool, bool)>>,
    /// What has been taken apart, and whether it held.
    seen: HashSet<(Bool, bool)>,
}

impl Settled {
    /// Notes that these hold as well. `false` if it is easy to see that they
    /// cannot.
    fn add(&mut self, all: &[Bool]) -> bool {
        let mut waiting: Vec<(Bool, bool)> = all.iter().map(|b| (b.clone(), true)).collect();
        loop {
            while let Some((b, holds)) = waiting.pop() {
                if !self.seen.insert((b.clone(), holds)) {
                    continue;
                }
                let parts = || truths_in(&b);
                match b.safe_decl().map(|d| d.kind()) {
                    Ok(DeclKind::True) if !holds => return false,
                    Ok(DeclKind::False) if holds => return false,
                    Ok(DeclKind::True | DeclKind::False) => {}
                    Ok(DeclKind::Not) => waiting.extend(parts().map(|p| (p, !holds))),
                    Ok(DeclKind::And) if holds => waiting.extend(parts().map(|p| (p, true))),
                    Ok(DeclKind::Or) if !holds => waiting.extend(parts().map(|p| (p, false))),
                    Ok(DeclKind::And | DeclKind::Or) => {
                        self.open.push(parts().map(|p| (p, holds)).collect());
                    }
                    _ => {
                        if self.these.insert(b, holds).is_some_and(|before| before != holds) {
                            return false;
                        }
                    }
                }
            }
            // Where only one is left that can be, it has to.
            let mut clear = Clear::new(&self.these);
            let mut never = false;
            self.open.retain_mut(|any| {
                any.retain(|(b, holds)| clear.is_known(b) != Some(!*holds));
                never |= any.is_empty();
                if any.len() == 1 {
                    waiting.append(any);
                }
                !any.is_empty()
            });
            if never || waiting.is_empty() {
                return !never;
            }
        }
    }
}

/// What it depends on whether this holds.
fn atoms(b: &Bool) -> HashSet<Bool> {
    let (mut found, mut seen) = (HashSet::new(), HashSet::new());
    let mut waiting = vec![b.clone()];
    while let Some(b) = waiting.pop() {
        if !seen.insert(b.clone()) {
            continue;
        }
        match b.safe_decl().map(|d| d.kind()) {
            Ok(DeclKind::And | DeclKind::Or | DeclKind::Not) => waiting.extend(truths_in(&b)),
            Ok(DeclKind::True | DeclKind::False) => {}
            _ => {
                found.insert(b);
            }
        }
    }
    found
}

fn truths_in(b: &Bool) -> impl Iterator<Item = Bool> + use<> {
    b.children().into_iter().filter_map(|c| c.as_bool())
}

/// Whether something holds, if that is clear from its parts. Each part is looked
/// at once: conditions share so many that there can be no end to it otherwise.
struct Clear<'a> {
    these: &'a HashMap<Bool, bool>,
    seen: HashMap<Bool, Option<bool>>,
}

impl<'a> Clear<'a> {
    fn new(these: &'a HashMap<Bool, bool>) -> Self {
        Clear { these, seen: HashMap::new() }
    }

    fn is_known(&mut self, b: &Bool) -> Option<bool> {
        let kind = b.safe_decl().map(|d| d.kind());
        if !matches!(kind, Ok(DeclKind::And | DeclKind::Or | DeclKind::Not)) {
            return match kind {
                Ok(DeclKind::True) => Some(true),
                Ok(DeclKind::False) => Some(false),
                _ => self.these.get(b).copied(),
            };
        }
        if let Some(known) = self.seen.get(b) {
            return *known;
        }
        let known = match kind {
            Ok(DeclKind::Not) => truths_in(b).next().and_then(|b| self.is_known(&b)).map(|is| !is),
            Ok(DeclKind::And) => self.any(b, false),
            _ => self.any(b, true),
        };
        self.seen.insert(b.clone(), known);
        known
    }

    /// Whether one of the parts is so, which settles it.
    fn any(&mut self, b: &Bool, so: bool) -> Option<bool> {
        let mut all = Some(!so);
        for part in truths_in(b) {
            match self.is_known(&part) {
                Some(is) if is == so => return Some(so),
                Some(_) => {}
                None => all = None,
            }
        }
        all
    }
}

impl Region {
    /// Nobody can change it.
    pub fn is_constant(&self) -> bool {
        !self.constant.is_empty()
    }

    /// Whether the objects that both were made for have no byte in common.
    pub fn is_apart(&self, other: &Region) -> bool {
        self.apart.borrow().iter().any(|r| std::ptr::eq(*r, other))
    }

    /// Whether so many bytes from here have none in common with the object that
    /// the other one was made for.
    pub fn is_outside(&self, from: &Int, count: &Int, other: &Region) -> bool {
        let same = |(r, f, n): &(*const Region, Int, Int)| {
            std::ptr::eq(*r, other) && f == from && n == count
        };
        self.outside.borrow().iter().any(same)
    }

    /// The bytes that something is claimed about, if their number is not
    /// constant: where they start, and how many there are.
    pub fn ranges(&self) -> Vec<(Int, Int)> {
        let mut all: Vec<(Int, Int)> = vec![];
        for c in self.claims.borrow().iter().filter(|c| c.count.as_u64().is_none()) {
            let range = (c.from.clone(), c.count.clone());
            if !all.contains(&range) {
                all.push(range);
            }
        }
        all
    }

    /// Whether these two ranges have no byte in common.
    pub fn is_parted(&self, here: &(Int, Int), other: &Region, there: &(Int, Int)) -> bool {
        let same = |(a, r, b): &Parted| std::ptr::eq(*r, other) && a == here && b == there;
        self.parted.borrow().iter().any(same)
    }

    /// Whether these bytes are surely inside of the object that it was made for.
    pub fn is_in_object(&self, offset: &Nat, count: u64) -> bool {
        let at = self.start.distance(offset);
        at.is_some_and(|at| at + count <= BigUint::from(self.room))
    }

    /// Whether these bytes of the object that it was made for have a value.
    pub fn is_filled(&self, offset: &Nat, count: u64) -> bool {
        let Some(at) = self.start.distance(offset).and_then(|at| u64::try_from(at).ok()) else {
            return false;
        };
        let mut done = at;
        for (from, size) in &self.filled {
            if *from <= done && done < from + size {
                done = from + size;
            }
        }
        done >= at.saturating_add(count)
    }
}

/// What a model says about a region.
impl Region {
    pub fn read(
        &self,
        model: &stemma_solver::z3::Model,
        limit: u64,
    ) -> Option<crate::value::Block> {
        let whole = |i: &Int| model.eval(i, true)?.as_u64();
        let truth = |b: &Bool| model.eval(b, true)?.as_bool();
        let size = whole(&self.size.value).filter(|size| *size <= limit)?;
        let claims = self.claims.borrow();
        let first = claims.iter().filter(|c| c.log.is_none());
        let held: Vec<&AllWritten> = first.filter(|c| truth(&c.holds) == Some(true)).collect();
        let start = whole(&self.start.value)?;
        let filled = |i: u64| {
            let here = |(at, n): &(u64, u64)| (*at..at + n).contains(&i.wrapping_sub(start));
            self.filled.iter().any(here)
        };
        let mut bytes = vec![];
        for i in 0..size {
            let at = Int::from_u64(i);
            let written = truth(&self.written.apply(&[&at]).as_bool()?)?
                || filled(i)
                || held.iter().any(|c| truth(&c.covers(&at)) == Some(true));
            // Nothing was said about most places. Bytes of a stream are the same
            // ones there.
            let part = held.iter().find_map(|c| Some((c, c.part.as_ref()?)));
            let part = part.filter(|(c, _)| truth(&c.covers(&at)) == Some(true));
            let byte = match part {
                Some((c, part)) => part.of.peek(&part.index(&(&at - &c.from), &c.count)),
                None => self.bytes.apply(&[&at]).as_int()?,
            };
            let byte = whole(&byte).and_then(|b| b.try_into().ok()).unwrap_or(0);
            bytes.push(written.then_some(byte));
        }
        let mut pointers: Vec<(u64, crate::value::Pointer)> = vec![];
        for (at, pointer) in self.pointers.borrow().iter() {
            let Some(at) = whole(at).filter(|at| *at < size) else { continue };
            if pointers.iter().all(|(other, _)| *other != at) {
                pointers.push((at, pointer.value(model)?));
            }
        }
        pointers.sort_by_key(|(at, _)| *at);
        Some(crate::value::Block {
            pointers,
            id: whole(&self.id)?,
            address: whole(&self.address)?,
            live: truth(&self.live)?,
            constant: truth(&self.lasts)?,
            bytes,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each condition is in the next one twice. Whoever follows each way to the
    /// first one never gets there.
    #[test]
    fn what_is_shared_is_looked_at_once() {
        let first = Bool::new_const("first");
        let mut b = first.clone();
        for n in 0..200 {
            let (p, q) = (Bool::new_const(format!("p{n}")), Bool::new_const(format!("q{n}")));
            b = Bool::and(&[Bool::or(&[&b, &p]), Bool::or(&[&b, &q])]);
        }
        let mut settled = Settled::default();
        assert!(settled.add(&[b.clone()]));
        assert_eq!(Clear::new(&settled.these).is_known(&b), None);
        assert_eq!(Clear::new(&HashMap::from([(first, true)])).is_known(&b), Some(true));
    }
}
