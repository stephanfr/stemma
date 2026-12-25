//! What is known about the unknowns of a proof, whatever path is taken: the
//! ranges of numbers, the bytes behind pointers, and what sums mean.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_bigint::BigUint;
use stemma_core::ast::Package;
use stemma_solver::z3::ast::{Ast, Bool, Int};
use stemma_solver::z3::{FuncDecl, Sort};

use crate::encode::{Term, bv};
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
    /// Set if some value was made arbitrary because it could not be encoded.
    pub approximate: Cell<bool>,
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
    bytes: FuncDecl,
    written: FuncDecl,
    /// The places whose bytes were asked for.
    asked: RefCell<Vec<Int>>,
    claims: RefCell<Vec<AllWritten>>,
}

/// `holds` exactly if these bytes were all written.
#[derive(Clone)]
struct AllWritten {
    holds: Bool,
    from: Int,
    count: Int,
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
            approximate: Cell::new(false),
            next: Cell::new(0),
        }
    }

    pub fn facts(&self) -> Vec<Bool> {
        self.facts.borrow().clone()
    }

    fn learn(&self, fact: Bool) {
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
        let int = Sort::int();
        let part = |what: &str| self.name(&format!("{name}.{what}"));
        let region = Rc::new(Region {
            id: Int::fresh_const(name),
            size: self.nat(name, 64),
            start: self.nat(name, 64),
            live: Bool::fresh_const(name),
            address: Int::fresh_const(name),
            bytes: FuncDecl::new(part("bytes"), &[&int], &int),
            written: FuncDecl::new(part("written"), &[&int], &Sort::bool()),
            asked: RefCell::default(),
            claims: RefCell::default(),
        });
        self.learn(region.id.ge(1));
        self.learn(region.address.ge(1));
        self.learn(region.address.lt(power(64)));
        self.regions.borrow_mut().push(region.clone());
        region
    }

    /// Conditions for small examples, the smallest first. They leave no part of a
    /// sum unknown, which is the most common reason for a wrong one.
    pub fn small(&self) -> Vec<Vec<Bool>> {
        let regions = self.regions.borrow();
        let counts = self.counts.borrow();
        if regions.is_empty() && counts.is_empty() {
            return vec![];
        }
        let limited = |size: u64| {
            let whole = regions.iter().flat_map(|r| {
                [r.size.value.le(size), r.start.value.eq(Int::from_i64(0)), r.live.clone()]
            });
            whole.chain(counts.iter().map(|n| n.le(self.unfold))).collect()
        };
        vec![limited(8), limited(64)]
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
            for claim in region.claims.borrow().iter() {
                self.learn(Bool::and(&[&claim.holds, &claim.covers(at)]).implies(&written));
            }
        }
        written
    }

    /// Whether these bytes were all written. Nothing is said with quantifiers,
    /// since solvers answer them badly: if it holds, it is used for each byte
    /// that is asked about, and if not, there is one that was not written.
    pub fn all_written(&self, region: &Region, from: &Int, count: &Int) -> Bool {
        let known = region.claims.borrow();
        if let Some(claim) = known.iter().find(|c| c.from == *from && c.count == *count) {
            return claim.holds.clone();
        }
        drop(known);
        let claim = AllWritten {
            holds: Bool::fresh_const("written"),
            from: from.clone(),
            count: count.clone(),
        };
        for at in region.asked.borrow().iter() {
            let written = region.written.apply(&[at]).as_bool().expect("a truth value");
            self.learn(Bool::and(&[&claim.holds, &claim.covers(at)]).implies(&written));
        }
        region.claims.borrow_mut().push(claim.clone());
        let missing = Int::fresh_const("missing");
        let absent = Bool::and(&[&claim.covers(&missing), &self.written(region, &missing).not()]);
        self.learn(Bool::or(&[&claim.holds, &absent]));
        claim.holds
    }

    /// The sum of `term(0)`, `term(1)`, … up to `term(count - 1)`. `general` is
    /// the term for an unknown place, the same one for equal sums.
    pub fn sum(
        &self,
        count: &Int,
        general: &Int,
        never_negative: bool,
        term: &dyn Fn(&Int) -> Result<Int, String>,
    ) -> Result<Int, String> {
        let known = self.sums.borrow().get(general).cloned();
        let function = known.unwrap_or_else(|| {
            let function = FuncDecl::new(self.name("sum"), &[&Sort::int()], &Sort::int());
            let function = Rc::new(function);
            self.sums.borrow_mut().insert(general.clone(), function.clone());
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
        Ok(at(count))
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
        let held: Vec<&AllWritten> =
            claims.iter().filter(|c| truth(&c.holds) == Some(true)).collect();
        let mut bytes = vec![];
        for i in 0..size {
            let at = Int::from_u64(i);
            let written = truth(&self.written.apply(&[&at]).as_bool()?)?
                || held.iter().any(|c| truth(&c.covers(&at)) == Some(true));
            let byte = whole(&self.bytes.apply(&[&at]).as_int()?).unwrap_or(0) as u8;
            bytes.push(written.then_some(byte));
        }
        Some(crate::value::Block {
            id: whole(&self.id)?,
            address: whole(&self.address)?,
            live: truth(&self.live)?,
            bytes,
        })
    }
}
