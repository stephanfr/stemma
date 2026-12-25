//! What is known about the unknowns of a proof, whatever path is taken: the
//! ranges of numbers, the bytes behind pointers, and what sums mean.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_bigint::BigUint;
use stemma_core::ast::Package;
use stemma_solver::z3::ast::{Ast, Bool, Int};
use stemma_solver::z3::{FuncDecl, Sort};

use crate::encode::{Encoded, Term, bv};
use crate::memory::{self, Log, Memory};
use crate::pointer::{Base, Pointer};
use crate::whole::{Nat, power};

pub struct Symbols<'a> {
    pub package: &'a Package,
    /// Whether fixed-width integers are whole numbers instead of bit-vectors.
    pub whole: bool,
    /// How many times each sum is taken apart from its end.
    pub unfold: u32,
    /// True whatever happens. Every query has to include them.
    facts: RefCell<Vec<Bool>>,
    known: RefCell<HashSet<Bool>>,
    /// Memory that was there before the function was called.
    pub regions: RefCell<Vec<Rc<Region>>>,
    sums: RefCell<HashMap<Int, Rc<FuncDecl>>>,
    /// The upper ends of sums.
    pub counts: RefCell<Vec<Int>>,
    unfolded: RefCell<HashSet<Int>>,
    /// Sums that are not inside of others, to compare them with each other.
    outer: RefCell<Vec<Summed>>,
    /// Whether what is said now is about a call. Only then can one sum be
    /// written in two ways.
    pub calling: Cell<bool>,
    /// Set if some value was made arbitrary because it could not be encoded.
    pub approximate: Cell<bool>,
    /// For conditions that are about no memory.
    pub empty: Memory,
    next: Cell<u32>,
}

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
            sums: RefCell::default(),
            counts: RefCell::default(),
            unfolded: RefCell::default(),
            outer: RefCell::default(),
            calling: Cell::new(false),
            approximate: Cell::new(false),
            empty: Memory::default(),
            next: Cell::new(0),
        }
    }

    pub fn facts(&self) -> Vec<Bool> {
        self.facts.borrow().clone()
    }

    pub fn learn(&self, fact: Bool) {
        if self.known.borrow_mut().insert(fact.clone()) {
            self.facts.borrow_mut().push(fact);
        }
    }

    fn name(&self, what: &str) -> String {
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
        let start = self.nat(name, 64);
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
        for other in self.regions.borrow().iter() {
            let same = Bool::and(&[
                &region.size.value.eq(&other.size.value),
                &region.address.eq(&other.address),
                &region.live.eq(&other.live),
            ]);
            self.learn(region.id.eq(&other.id).implies(&same));
        }
        self.regions.borrow_mut().push(region.clone());
        region
    }

    /// What an object may be after a call has changed it. No pointer leads
    /// here: this only stands for contents.
    pub fn contents(&self, name: &str, size: u64, owns: Vec<usize>) -> Rc<Region> {
        let known = Known { room: size, ..Known::default() };
        let start = Nat::constant(64, &BigUint::ZERO);
        let region = self.new_region(name, start, Bool::from_bool(true), known, owns);
        self.learn(region.size.value.eq(Int::from_u64(size)));
        region
    }

    /// A place with so many bytes, about which nothing else is known.
    pub fn anything(&self, count: &Nat) -> Encoded<Pointer> {
        let size = count.known.as_ref().and_then(|n| u64::try_from(n).ok());
        let size = size.ok_or("a number of bytes to copy that is not constant")?;
        let known = Known { room: size, align: 0, filled: vec![(0, size)] };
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
            owns,
            pointers: RefCell::default(),
            bytes: FuncDecl::new(part("bytes"), &[&int], &int),
            written: FuncDecl::new(part("written"), &[&int], &Sort::bool()),
            asked: RefCell::default(),
            claims: RefCell::default(),
        });
        self.learn(region.id.ge(1));
        self.learn(region.address.ge(1));
        self.learn(region.address.lt(power(64)));
        region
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
    /// sum unknown, which is the most common reason for a wrong one.
    pub fn small(&self) -> Vec<Vec<Bool>> {
        let regions = self.regions.borrow();
        let counts = self.counts.borrow();
        if regions.is_empty() && counts.is_empty() {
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
            whole.chain(counts.iter().map(|n| n.le(self.unfold))).chain(pairs).collect()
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
        let written = region.written.apply(&[at]).as_bool().expect("a truth value");
        if !region.asked.borrow().contains(at) {
            region.asked.borrow_mut().push(at.clone());
            for (from, size) in &region.filled {
                let from = &region.start.value + Int::from_u64(*from);
                let here = Bool::and(&[&at.ge(&from), &at.lt(&from + *size)]);
                self.learn(here.implies(&written));
            }
            let claims = region.claims.borrow().clone();
            for claim in &claims {
                self.use_claim(region, claim, at);
            }
        }
        written
    }

    fn use_claim(&self, region: &Region, claim: &AllWritten, at: &Int) {
        let written = memory::written_at(region, at, &claim.log, self);
        self.learn(Bool::and(&[&claim.holds, &claim.covers(at)]).implies(&written));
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
