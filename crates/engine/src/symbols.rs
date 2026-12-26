//! What is known about the unknowns of a proof, whatever path is taken: the
//! ranges of numbers, the bytes behind pointers, and what sums mean.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::Duration;

use num_bigint::BigUint;
use stemma_core::ast::Package;
use stemma_solver::z3::ast::{Ast, Bool, Int};
use stemma_solver::z3::{FuncDecl, Sort};
use stemma_solver::{Answer, Limits, Query};

use crate::encode::{Encoded, Term, bv};
use crate::memory::{self, Log, Memory};
use crate::pointer::{Base, Pointer};
use crate::recursive::Uses;
use crate::relevant::Names;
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
    known: RefCell<HashSet<Bool>>,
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
    /// Nothing was ever written here but what a log says.
    empty: bool,
    /// What a constant holds, or nothing.
    constant: Vec<u8>,
    /// Parts of the object that have a value, as offsets from its start.
    filled: Vec<(u64, u64)>,
    /// Memory that the program made, and that pointers in here may point to.
    pub owns: Vec<usize>,
    /// The pointers that were found in it, by their place.
    pointers: RefCell<Vec<(Int, Pointer)>>,
    bytes: FuncDecl,
    written: FuncDecl,
    /// The places whose bytes were asked for.
    asked: RefCell<Vec<Int>>,
    claims: RefCell<Vec<AllWritten>>,
    /// The objects that have no byte in common with this one, by the addresses
    /// of their regions here. All of them live as long as the symbols.
    apart: RefCell<Vec<*const Region>>,
    /// Objects that have no byte in common with so many bytes from a place here.
    outside: RefCell<Vec<(*const Region, Int, Int)>>,
}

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
    holds: Bool,
    from: Int,
    count: Int,
    log: Log,
}

/// What is known about a region from the start.
#[derive(Default)]
pub struct Known {
    pub room: u64,
    pub align: u64,
    pub filled: Vec<(u64, u64)>,
    pub empty: bool,
    pub constant: Vec<u8>,
}

impl AllWritten {
    fn covers(&self, at: &Int) -> Bool {
        Bool::and(&[&at.ge(&self.from), &at.lt(&self.from + &self.count)])
    }
}

impl std::fmt::Debug for Region {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "region {}", self.id)
    }
}

impl<'a> Symbols<'a> {
    pub fn new(package: &'a Package, whole: bool) -> Self {
        Symbols {
            package,
            whole,
            unfold: 2,
            facts: RefCell::default(),
            known: RefCell::default(),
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
        if self.known.borrow_mut().insert(fact.clone()) {
            self.facts.borrow_mut().push(fact);
        }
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
        self.region_of(name, Known::default())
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
        let region = Rc::new(Region {
            id: Int::fresh_const(name),
            size: self.nat(name, 64),
            start,
            live,
            address: Int::fresh_const(name),
            room: known.room,
            align: known.align,
            filled: known.filled,
            empty: known.empty,
            constant: known.constant,
            owns,
            pointers: RefCell::default(),
            bytes: FuncDecl::new(part("bytes"), &[&int], &int),
            written: FuncDecl::new(part("written"), &[&int], &Sort::bool()),
            asked: RefCell::default(),
            claims: RefCell::default(),
            apart: RefCell::default(),
            outside: RefCell::default(),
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
        // A claim about copied bytes asks about the place that they came from,
        // which can go on forever. Whatever is left out here is only missing.
        if self.using.get() < DEEP && !region.asked.borrow().contains(at) {
            region.asked.borrow_mut().push(at.clone());
            let here = region.filled.iter().map(|(from, size)| {
                let (from, end) = (region.start.further(*from), region.start.further(from + size));
                Bool::and(&[&at.ge(&from), &at.lt(&end)])
            });
            let here: Vec<Bool> = here.collect();
            if !here.is_empty() {
                self.learn(Bool::or(&here).implies(&written));
            }
            let claims = region.claims.borrow().clone();
            for claim in &claims {
                self.use_claim(region, claim, at);
            }
        }
        written
    }

    fn use_claim(&self, region: &Region, claim: &AllWritten, at: &Int) {
        if let (Some(at), Some(from), Some(count)) =
            (at.as_u64(), claim.from.as_u64(), claim.count.as_u64())
            && !(from..from.saturating_add(count)).contains(&at)
        {
            return;
        }
        self.using.set(self.using.get() + 1);
        let written = memory::written_at(region, at, &claim.log, self);
        self.using.set(self.using.get() - 1);
        self.learn(Bool::and(&[&claim.holds, &claim.covers(at)]).implies(&written));
    }

    /// The most that a number of bytes can be, if that is known.
    pub fn most(&self, count: &Int) -> Option<u64> {
        count.as_u64().or_else(|| self.most.borrow().get(count).copied())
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
            for claim in region.claims.borrow().iter().filter(|c| c.count.as_u64().is_none()) {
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
        if let Some(holds) = self.claimed(region, from, count, log) {
            return holds;
        }
        let claim = AllWritten {
            holds: Bool::fresh_const("written"),
            from: from.clone(),
            count: count.clone(),
            log: log.clone(),
        };
        let asked = region.asked.borrow().clone();
        for at in &asked {
            self.use_claim(region, &claim, at);
        }
        region.claims.borrow_mut().push(claim.clone());
        let missing = Int::fresh_const("missing");
        let written = memory::written_at(region, &missing, log, self);
        let absent = Bool::and(&[&claim.covers(&missing), &written.not()]);
        self.learn(Bool::or(&[&claim.holds, &absent]));
        // Other claims have to say something about this place too.
        self.written(region, &missing);
        claim.holds
    }

    /// What stands for whether these bytes have been written, if it was asked
    /// before.
    pub fn claimed(&self, region: &Region, from: &Int, count: &Int, log: &Log) -> Option<Bool> {
        let known = region.claims.borrow();
        let same =
            |c: &&AllWritten| c.from == *from && c.count == *count && memory::same_log(&c.log, log);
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
            let byte = whole(&self.bytes.apply(&[&at]).as_int()?).unwrap_or(0) as u8;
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
            bytes,
        })
    }
}
