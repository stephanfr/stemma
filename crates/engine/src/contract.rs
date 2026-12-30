//! What a contract means: as solver terms, and as values. The two share no
//! code, like the two readings of Core.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;
use std::sync::Arc;

use num_bigint::{BigInt, BigUint, Sign};
use stemma_core::ast::{ByteOrder, Package, Referred, Refers, Type};
use stemma_solver::z3::Model;
use stemma_solver::z3::ast::{Ast, BV, Bool, Int};
use stemma_solver::z3::{FuncDecl, Sort};
use stemma_solver::{Answer, Query};
use stemma_spec::checked::{
    Argument, Body, Bytes, Comparison, Contract, Count, Holds, Load, Loop, Moment, Number, Object,
    Outcome, Recursive, Rule, Shared, Slot, Truth, Value as Expr,
};
use stemma_spec::{Place, limits};

use crate::check::Options;
use crate::encode::{self, Encoded, Term, bv};
use crate::memory::{Memory, Own, Within, never};
use crate::pointer;
use crate::recursive::{self, Frame};
use crate::shared::{Common, Part as Stretch};
use crate::store::Store;
use crate::symbols::{Known, Symbols};
use crate::value::{self, Pointer, Value, signed};
use crate::whole::{Nat, int};

/// The contracts that hold, by the instance they are about, and what is claimed
/// about loops.
#[derive(Debug, Clone, Default)]
pub struct Contracts<'a> {
    functions: HashMap<&'a str, &'a Contract>,
    /// What functions without a contract are checked for: that they work with
    /// valid arguments. No call relies on these.
    pub valid: HashMap<&'a str, &'a Contract>,
    /// Why others cannot be checked without a contract.
    pub unclear: HashMap<&'a str, &'a str>,
    /// By the program and the loop's ID there.
    pub loops: HashMap<(&'a str, &'a str), &'a Loop>,
    /// What the rules of the types say about each object of a type. A loop is
    /// tried with these, and they are proved of it each time.
    pub objects: HashMap<&'a str, &'a [stemma_spec::checked::Rule]>,
    /// The types whose objects several tasks use at the same time.
    pub shared: HashMap<&'a str, &'a Shared>,
    /// Which of the tasks that may call the function runs it now, by its number
    /// in the contract.
    pub acting: usize,
}

impl<'a> Contracts<'a> {
    pub fn new() -> Self {
        Contracts::default()
    }

    pub fn with_loops(mut self, loops: impl IntoIterator<Item = &'a Loop>) -> Self {
        self.loops = loops.into_iter().map(|l| ((&*l.instance, &*l.id), l)).collect();
        self
    }

    /// Everything in a set of specs.
    pub fn of<O>(set: &'a stemma_spec::set::Set<O>) -> Self {
        let functions = set.contracts.iter().map(|(_, c)| (c.instance.as_str(), c));
        let mut all = functions.collect::<Contracts>();
        all = all.with_loops(set.loops.iter().map(|(_, l)| l));
        all.valid = set.valid.iter().map(|c| (c.instance.as_str(), c)).collect();
        all.objects = set.objects.iter().map(|(ty, r)| (ty.as_str(), &r[..])).collect();
        all.shared = set.shared.iter().map(|(ty, s)| (ty.as_str(), s)).collect();
        all.unclear = set.unclear.iter().map(|(i, r)| (i.as_str(), r.as_str())).collect();
        all
    }

    /// The same when another one of the tasks that may call the function runs it.
    pub fn acted_by(&self, acting: usize) -> Contracts<'a> {
        Contracts { acting, ..self.clone() }
    }

    /// The task that runs a function with this contract, if it names any.
    pub fn task<'c>(&self, contract: &'c Contract) -> Option<&'c str> {
        contract.by.get(self.acting).map(String::as_str)
    }

    /// What a function is checked against.
    pub fn about(&self, instance: &str) -> Option<&'a Contract> {
        self.functions.get(instance).or_else(|| self.valid.get(instance)).copied()
    }
}

impl<'a> Deref for Contracts<'a> {
    type Target = HashMap<&'a str, &'a Contract>;
    fn deref(&self) -> &Self::Target {
        &self.functions
    }
}

impl DerefMut for Contracts<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.functions
    }
}

impl<'a> FromIterator<(&'a str, &'a Contract)> for Contracts<'a> {
    fn from_iter<I: IntoIterator<Item = (&'a str, &'a Contract)>>(contracts: I) -> Self {
        Contracts { functions: contracts.into_iter().collect(), ..Contracts::default() }
    }
}

// As solver terms

/// Reads an expression of the program where a loop starts over.
type Inside<'a, T> = &'a dyn Fn(&Expr) -> T;

/// What the names in a contract or a claim stand for.
pub(crate) struct Scope<'a> {
    pub symbols: &'a Symbols<'a>,
    pub args: &'a [Term],
    pub result: Option<&'a Term>,
    /// In a loop: the variables of the program.
    pub inside: Option<Inside<'a, Encoded<Term>>>,
    /// The memory when the function is called, and when it is done.
    pub before: &'a Memory,
    pub after: &'a Memory,
    places: RefCell<Vec<(u32, Int)>>,
    /// What has to be there for the condition to have a meaning.
    needs: RefCell<Vec<Bool>>,
    /// The conditions under which what is read now matters.
    pub path: RefCell<Vec<Bool>>,
    /// Definitions that use themselves, and that this is inside of.
    pub frames: RefCell<Vec<Frame>>,
    /// Where such a one uses itself, if only that is asked for.
    pub calls: Option<&'a RefCell<Vec<(Bool, Frame)>>>,
    /// What bytes of a stream that are asked about are surely among, wherever
    /// the condition matters: where they start, how many they are, and that.
    pub around: Vec<(Int, Int, Within)>,
}

/// A number as the solver sees it: with a sign and enough bits for every value
/// it can have, since mixing bit-vectors with integers is very slow. A function
/// that needs integers has no bit-vectors at all.
enum Numeral {
    Constant(BigInt),
    Bits(BV),
    Unbounded(Int),
}

impl Numeral {
    fn unbounded(self) -> Int {
        match self {
            Numeral::Constant(n) => int(&n),
            Numeral::Bits(b) => b.to_int(true),
            Numeral::Unbounded(i) => i,
        }
    }

    fn bits(self) -> Result<BV, Int> {
        match self {
            Numeral::Constant(n) => {
                let width = n.bits() as u32 + 1;
                let size = BigInt::from(1) << width;
                let positive = if n.sign() == Sign::Minus { n + size } else { n };
                Ok(bv(width, &positive.to_biguint().expect("not negative")))
            }
            Numeral::Bits(b) => Ok(b),
            Numeral::Unbounded(i) => Err(i),
        }
    }
}

/// Both as bit-vectors, or both as integers.
enum Both {
    Bits(BV, BV),
    Unbounded(Int, Int),
}

fn widened(a: &BV, width: u32) -> BV {
    if a.get_size() == width { a.clone() } else { a.sign_ext(width - a.get_size()) }
}

/// The position that a number is counted from.
fn position_in(n: &Number) -> Option<&Count> {
    match n {
        Number::Position(count) => Some(count),
        Number::Add(a, b) => position_in(a).or_else(|| position_in(b)),
        Number::Subtract(a, _) => position_in(a),
        _ => None,
    }
}

/// Whether it is clear from how it is written that a number is not negative.
fn never_negative(n: &Number) -> bool {
    match n {
        Number::Constant(n) => n.sign() != Sign::Minus,
        Number::Of { signed, .. } => !signed,
        Number::Remainder(..) | Number::Bound(_) => true,
        Number::Add(a, b) | Number::Multiply(a, b) | Number::If(_, a, b) => {
            never_negative(a) && never_negative(b)
        }
        Number::Divide(a, by) => never_negative(a) && by.sign() == Sign::Plus,
        Number::Sum { value, .. } => never_negative(value),
        Number::Position(_) => true,
        Number::Unbounded(_) | Number::Subtract(..) | Number::Applied(_) | Number::Again(_) => {
            false
        }
    }
}

impl<'a> Scope<'a> {
    pub fn new(symbols: &'a Symbols<'a>, args: &'a [Term]) -> Self {
        Scope {
            symbols,
            args,
            result: None,
            inside: None,
            before: &symbols.empty,
            after: &symbols.empty,
            places: RefCell::default(),
            needs: RefCell::default(),
            path: RefCell::default(),
            frames: RefCell::default(),
            calls: None,
            around: vec![],
        }
    }

    pub fn in_memory(self, before: &'a Memory, after: &'a Memory) -> Self {
        Scope { before, after, ..self }
    }

    pub fn memory(&self, when: Moment) -> &'a Memory {
        match when {
            Moment::Before => self.before,
            Moment::After => self.after,
        }
    }

    /// Finds something out, and what has to be there for it.
    pub fn apart<T>(&self, find: impl FnOnce() -> Encoded<T>) -> Encoded<(T, Bool)> {
        let outer = self.needs.take();
        let found = find();
        let needs = self.needs.replace(outer);
        Ok((found?, encode::all(&needs)))
    }

    fn need(&self, need: Bool) {
        if need.as_bool() != Some(true) {
            self.needs.borrow_mut().push(need);
        }
    }

    /// Whether it holds. Nothing holds about a value that is not there.
    pub fn truth(&self, t: &Truth) -> Encoded<Bool> {
        let (holds, needs) = self.apart(|| self.holds(t))?;
        Ok(if needs.as_bool() == Some(true) { holds } else { Bool::and(&[&needs, &holds]) })
    }

    /// Whether the value is there and equals another one.
    pub fn is(&self, v: &Expr, other: &Term) -> Encoded<Bool> {
        let (value, needs) = self.apart(|| self.value(v))?;
        let same = other.equals(&value);
        Ok(if needs.as_bool() == Some(true) { same } else { Bool::and(&[&needs, &same]) })
    }

    /// Reads something that only matters under a condition.
    fn under<T>(&self, condition: Bool, read: impl FnOnce() -> T) -> T {
        self.path.borrow_mut().push(condition);
        let found = read();
        self.path.borrow_mut().pop();
        found
    }

    /// One of two, of which only that one has to be there.
    fn one_of<T>(
        &self,
        condition: &Bool,
        a: impl FnOnce() -> Encoded<T>,
        b: impl FnOnce() -> Encoded<T>,
    ) -> Encoded<(T, T)> {
        let (a, m) = self.under(condition.clone(), || self.apart(a))?;
        let (b, n) = self.under(condition.not(), || self.apart(b))?;
        self.need(if m == n { m } else { condition.ite(&m, &n) });
        Ok((a, b))
    }

    fn both(&self, a: &Number, b: &Number) -> Encoded<Both> {
        Ok(self.alike(self.number(a)?, self.number(b)?))
    }

    fn alike(&self, a: Numeral, b: Numeral) -> Both {
        if self.symbols.whole {
            return Both::Unbounded(a.unbounded(), b.unbounded());
        }
        match (a.bits(), b.bits()) {
            (Ok(a), Ok(b)) => Both::Bits(a, b),
            (a, b) => {
                let int = |n: Result<BV, Int>| n.map_or_else(|i| i, |b| b.to_int(true));
                Both::Unbounded(int(a), int(b))
            }
        }
    }

    fn calculated(
        &self,
        (a, b): (&Number, &Number),
        width: fn(u32, u32) -> u32,
        bits: impl FnOnce(&BV, &BV) -> BV,
        unbounded: impl FnOnce(&Int, &Int) -> Int,
    ) -> Encoded<Numeral> {
        Ok(Self::combined(self.both(a, b)?, width, bits, unbounded))
    }

    fn combined(
        both: Both,
        width: fn(u32, u32) -> u32,
        bits: impl FnOnce(&BV, &BV) -> BV,
        unbounded: impl FnOnce(&Int, &Int) -> Int,
    ) -> Numeral {
        match both {
            Both::Bits(a, b) => {
                let width = width(a.get_size(), b.get_size());
                Numeral::Bits(bits(&widened(&a, width), &widened(&b, width)))
            }
            Both::Unbounded(a, b) => Numeral::Unbounded(unbounded(&a, &b)),
        }
    }

    fn number(&self, n: &Number) -> Encoded<Numeral> {
        let widest = |m: u32, n: u32| m.max(n) + 1;
        Ok(match n {
            Number::Constant(n) => Numeral::Constant(n.clone()),
            Number::Of { signed, value: v, .. } => match self.value(v)? {
                Term::Bv(b) => Numeral::Bits(if *signed { b } else { b.zero_ext(1) }),
                Term::Nat(n) => Numeral::Unbounded(if *signed { n.signed() } else { n.value }),
                _ => unreachable!("resolved"),
            },
            Number::Unbounded(v) => match self.value(v)? {
                Term::Int(i) => Numeral::Unbounded(i),
                _ => unreachable!("resolved"),
            },
            Number::Add(a, b) => match self.in_a_row(n)? {
                Some(n) => Numeral::Unbounded(n),
                None => self.calculated((a, b), widest, |a, b| a.bvadd(b), |a, b| a + b)?,
            },
            Number::Subtract(a, b) => {
                self.calculated((a, b), widest, |a, b| a.bvsub(b), |a, b| a - b)?
            }
            Number::Multiply(a, b) => {
                self.calculated((a, b), |m, n| m + n, |a, b| a.bvmul(b), |a, b| a * b)?
            }
            Number::Divide(a, by) => Numeral::Unbounded(self.integer(a)? / int(by)),
            Number::Remainder(a, by) => Numeral::Unbounded(self.integer(a)?.modulo(int(by))),
            Number::If(c, a, b) => {
                let c = self.holds(c)?;
                // Which of them is there depends on the condition.
                let (a, b) = self.one_of(&c, || self.number(a), || self.number(b))?;
                let both = self.alike(a, b);
                Self::combined(both, u32::max, |a, b| c.ite(a, b), |a, b| c.ite(a, b))
            }
            Number::Bound(name) => {
                let places = self.places.borrow();
                let place = places.iter().rev().find(|(n, _)| n == name).expect("inside its sum");
                Numeral::Unbounded(place.1.clone())
            }
            Number::Sum { name, count, value } => {
                let count = self.integer(count)?;
                let term = |place: &Int| {
                    self.places.borrow_mut().push((*name, place.clone()));
                    let term = self.integer(value);
                    self.places.borrow_mut().pop();
                    term
                };
                let depth = self.places.borrow().len();
                let general = term(&Int::new_const(format!("place!{depth}")))?;
                let sum =
                    self.symbols.sum(&count, &general, depth, never_negative(value), &term)?;
                Numeral::Unbounded(sum)
            }
            Number::Position(count) => Numeral::Unbounded(self.position(count)?),
            Number::Applied(it) => {
                Numeral::Unbounded(self.applied(it)?.as_int().expect("a number"))
            }
            Number::Again(args) => {
                Numeral::Unbounded(self.again(args)?.as_int().expect("a number"))
            }
        })
    }

    /// The value of a sum that spells out a number in memory by its bytes, such
    /// as `data[4] + 2^8 * data[5]`: what a program would read there. To put one
    /// together from its bytes is hard for solvers.
    fn in_a_row(&self, n: &Number) -> Encoded<Option<Int>> {
        if !self.symbols.whole {
            return Ok(None);
        }
        let mut bytes: Vec<(BigInt, &Bytes, &Number)> = vec![];
        let mut waiting = vec![n];
        while let Some(n) = waiting.pop() {
            let (weight, of) = match n {
                Number::Add(a, b) => {
                    waiting.extend([&**a, &**b]);
                    continue;
                }
                Number::Multiply(a, b) => match self.number(a)? {
                    Numeral::Constant(by) => (by, &**b),
                    _ => return Ok(None),
                },
                n => (BigInt::from(1), n),
            };
            let Number::Of { signed: false, width: 8, value } = of else { return Ok(None) };
            let Expr::Element(sequence, place) = &**value else { return Ok(None) };
            bytes.push((weight, sequence, place));
        }
        let count = bytes.len() as u64;
        bytes.sort_by(|a, b| a.0.cmp(&b.0));
        if self.symbols.package.header.byte_order == ByteOrder::Big {
            bytes.reverse();
        }
        let (_, sequence, first) = bytes[0];
        let constant = |n: &Number| Ok::<_, String>(self.integer(n)?.simplify().as_u64());
        let Some(from) = constant(first)? else { return Ok(None) };
        for (i, (weight, of, place)) in (0..).zip(&bytes) {
            let lower = match self.symbols.package.header.byte_order {
                ByteOrder::Little => i,
                ByteOrder::Big => count - 1 - i,
            };
            let next = *of == sequence && constant(place)? == Some(from + i);
            if !next || *weight != BigInt::from(1) << (8 * lower) {
                return Ok(None);
            }
        }
        let inside = constant(&sequence.size)?.is_some_and(|size| from + count <= size);
        if !matches!(count, 2 | 4 | 8) || !inside {
            return Ok(None);
        }
        let place = self.value(&sequence.pointer)?;
        let place = place.pointer().add(&Nat::constant(64, &from.into()), self.symbols);
        let memory = self.memory(sequence.when);
        let found = memory.load(&place, &Type::Bv(8 * count as u32), self.symbols)?;
        // Bytes that were stored as something else are read one by one.
        Ok(match found.value {
            Term::Nat(n) if never(&found.strange) => Some(n.value),
            _ => None,
        })
    }

    pub fn integer(&self, n: &Number) -> Encoded<Int> {
        Ok(self.number(n)?.unbounded())
    }

    /// An object that several tasks use, and where it is.
    fn common(&self, of: &Object) -> Encoded<(Rc<Common>, pointer::Pointer)> {
        let by = Nat::constant(64, &of.offset.into());
        let place = self.value(&of.pointer)?.pointer().add(&by, self.symbols);
        Ok((self.symbols.common(&place, &of.ty)?, place))
    }

    fn position(&self, count: &Count) -> Encoded<Int> {
        let (common, place) = self.common(&count.of)?;
        let memory = self.memory(count.when);
        if let pointer::Base::Own(_) = common.base {
            // Nobody else has used it yet, so nothing has started over.
            let args = [Term::Ptr(place)];
            let scope = Scope::new(self.symbols, &args).in_memory(memory, memory);
            return scope.integer(&count.is.rest);
        }
        let known = memory.counts.get(&(common.id, count.index)).cloned();
        Ok(known.unwrap_or_else(|| common.first(count.index)))
    }

    /// Where the byte with this number is in a ring of so many bytes. What the
    /// code keeps says so, if it starts over with the ring or every other time.
    /// The byte can also be so many after a position, up to a whole round.
    pub fn place_in_ring(&self, first: &Number, size: &Int) -> Encoded<Int> {
        let count = position_in(first).ok_or("a part of a ring that is not next to a position")?;
        let (_, place) = self.common(&count.of)?;
        let memory = self.memory(count.when);
        let args = [Term::Ptr(place)];
        let scope = Scope::new(self.symbols, &args).in_memory(memory, memory);
        let (rest, every) = (scope.integer(&count.is.rest)?, scope.integer(&count.is.every)?);
        let twice = rest.lt(size).ite(&rest, &(&rest - size));
        let int = Sort::int();
        let any = self
            .symbols
            .places
            .get_or_init(|| FuncDecl::new(self.symbols.name("place"), &[&int, &int], &int));
        let exact = matches!(first, Number::Position(_));
        let first = &self.integer(first)?;
        let any = any.apply(&[first, size]).as_int().expect("an integer");
        // It is what is left after dividing the number by the size.
        let inside = Bool::and(&[&any.ge(0), &any.lt(size)]);
        self.symbols.learn(Bool::or(&[&size.le(0), &inside]));
        let near = |rest: &Int| {
            if exact {
                return Ok::<_, String>(rest.clone());
            }
            let far = first - self.position(count)?;
            let place = &(rest + &far);
            let place = place.lt(size).ite(place, &(place - size));
            Ok(Bool::and(&[&far.ge(0), &far.le(size)]).ite(&place, &any))
        };
        Ok(every.eq(size * 2).ite(&near(&twice)?, &every.eq(size).ite(&near(&rest)?, &any)))
    }

    /// Whether memory has these bytes of a stream.
    fn part_is_there(&self, h: &Holds) -> Encoded<Bool> {
        let (of, _) = self.common(&h.of)?;
        let (place, size) = (self.value(&h.bytes.pointer)?, self.integer(&h.bytes.size)?);
        let (from, to) = (self.integer(&h.from)?, self.integer(&h.to)?);
        let first = h.ring.then(|| self.place_in_ring(&h.from, &size)).transpose()?;
        let (from, to) = (&from, &to);
        let part = Stretch { of, from: from.clone(), to: to.clone(), place: first, local: None };
        let memory = self.memory(h.bytes.when);
        let there = memory.has_part(place.pointer(), &size, part, &self.around, self.symbols);
        Ok(match h.ring {
            // More would not be told apart.
            true => Bool::and(&[&to.le(from + &size), &there]),
            false => Bool::and(&[&size.eq(to - from), &there]),
        })
    }

    /// The byte at a place of a sequence, and 0 outside of it.
    fn element(&self, sequence: &Bytes, place: &Number) -> Encoded<Int> {
        let pointer = self.value(&sequence.pointer)?;
        let (size, place) = (self.integer(&sequence.size)?, self.integer(place)?);
        // A constant that was calculated has to be seen as one.
        let constant = place.simplify();
        let place = if constant.as_i64().is_some() { constant } else { place };
        let zero = Int::from_i64(0);
        let end = size.simplify().as_i64();
        if place.as_i64().is_some_and(|n| n < 0 || end.is_some_and(|end| n >= end)) {
            return Ok(zero);
        }
        let memory = self.memory(sequence.when);
        let byte = memory.byte(pointer.pointer(), &place, self.symbols)?;
        Ok(Bool::and(&[&place.ge(0), &place.lt(&size)]).ite(&byte, &zero))
    }

    pub fn value(&self, v: &Expr) -> Encoded<Term> {
        Ok(match v {
            Expr::Param(i) => self.args[*i].clone(),
            Expr::Result => self.result.expect("resolved").clone(),
            Expr::Slot(n) => self.frames.borrow().last().expect("resolved").slots[*n].clone(),
            Expr::Local(_) | Expr::Held(..) => self.inside.expect("resolved")(v)?,
            Expr::Element(sequence, place) => {
                Term::Nat(Nat::new(8, self.element(sequence, place)?))
            }
            Expr::Field(record, field) => match self.value(record)? {
                Term::Rec(_, fields) => {
                    fields.into_iter().find(|(f, _)| f == field).expect("resolved").1
                }
                _ => unreachable!("resolved"),
            },
            Expr::Truth(t) => Term::Bool(self.holds(t)?),
            Expr::Load(load) => self.load(load)?,
            Expr::Moved(pointer, by) => {
                let by = match &**by {
                    Number::Constant(n) if n.sign() != Sign::Minus => {
                        Nat::constant(64, &n.to_biguint().expect("not negative"))
                    }
                    by => Nat::wrapped(64, &self.integer(by)?),
                };
                Term::Ptr(self.value(pointer)?.pointer().add(&by, self.symbols))
            }
            Expr::Whole(n) => Term::Int(self.integer(n)?),
            Expr::Wrap(width, n) => {
                let n = self.number(n)?;
                if let Numeral::Constant(n) = &n {
                    let size = BigInt::from(1) << *width;
                    let rest = ((n % &size) + &size) % size;
                    return Ok(self.symbols.bits(*width, &rest.to_biguint().expect("positive")));
                }
                if self.symbols.whole {
                    return Ok(Term::Nat(Nat::wrapped(*width, &n.unbounded())));
                }
                Term::Bv(match n.bits() {
                    Ok(b) if b.get_size() <= *width => widened(&b, *width),
                    Ok(b) => b.extract(width - 1, 0),
                    Err(i) => BV::from_int(&i, *width),
                })
            }
        })
    }

    /// What an object in memory holds.
    fn load(&self, load: &Load) -> Encoded<Term> {
        let offset = Nat::constant(64, &load.offset.into());
        let place = self.value(&load.pointer)?.pointer().add(&offset, self.symbols);
        let memory = self.memory(load.when);
        let stored = if load.ty == Type::Bool { &Type::Bv(8) } else { &load.ty };
        let found = memory.load(&place, stored, self.symbols)?;
        self.need(found.written);
        match (&load.ty, found.value) {
            (Type::Bool, Term::Nat(n)) => {
                self.need(n.value.le(1));
                Ok(Term::Bool(n.value.ge(1)))
            }
            (_, value) => Ok(value),
        }
    }

    pub fn holds(&self, t: &Truth) -> Encoded<Bool> {
        Ok(match t {
            Truth::Constant(b) => Bool::from_bool(*b),
            Truth::Of(v) => self.value(v)?.bool(),
            Truth::Not(a) => self.holds(a)?.not(),
            // What comes second only has to be there if it matters.
            Truth::And(a, b) => {
                let a = self.holds(a)?;
                let (b, needs) = self.under(a.clone(), || self.apart(|| self.holds(b)))?;
                self.guarded(&a, needs);
                Bool::and(&[a, b])
            }
            Truth::Or(a, b) => {
                let a = self.holds(a)?;
                let (b, needs) = self.under(a.not(), || self.apart(|| self.holds(b)))?;
                self.guarded(&a.not(), needs);
                Bool::or(&[a, b])
            }
            Truth::Same(a, b) => self.value(a)?.equals(&self.value(b)?),
            Truth::Compare(how, a, b) => {
                use Comparison::*;
                match self.both(a, b)? {
                    Both::Bits(a, b) => {
                        let width = a.get_size().max(b.get_size());
                        let (a, b) = (widened(&a, width), widened(&b, width));
                        match how {
                            Equal => a.eq(&b),
                            NotEqual => a.eq(&b).not(),
                            Less => a.bvslt(&b),
                            LessEqual => a.bvsle(&b),
                            Greater => b.bvslt(&a),
                            GreaterEqual => b.bvsle(&a),
                        }
                    }
                    Both::Unbounded(a, b) => match how {
                        Equal => a.eq(&b),
                        NotEqual => a.eq(&b).not(),
                        Less => a.lt(&b),
                        LessEqual => a.le(&b),
                        Greater => a.gt(&b),
                        GreaterEqual => a.ge(&b),
                    },
                }
            }
            Truth::Readable(bytes) => {
                let (pointer, count) = (self.value(&bytes.pointer)?, self.integer(&bytes.size)?);
                self.memory(bytes.when).readable(pointer.pointer(), &count, self.symbols)
            }
            Truth::Writable(bytes) => {
                let (pointer, count) = (self.value(&bytes.pointer)?, self.integer(&bytes.size)?);
                let pointer = pointer.pointer();
                let there = self.memory(bytes.when).writable(pointer, &count);
                // A pointer that was given could also lead to a constant.
                let constant = pointer.ways.iter().filter_map(|way| match &way.base {
                    pointer::Base::Given(region) => {
                        Some(Bool::and(&[&way.when, &region.lasts]))
                    }
                    _ => None,
                });
                let constant: Vec<Bool> = constant.collect();
                let none = Bool::or(&[&count.le(0), &Bool::or(&constant).not()]);
                Bool::and(&[there, none])
            }
            Truth::Apart(a, b) => {
                let (p, m) = (self.value(&a.pointer)?, self.integer(&a.size)?);
                let (q, n) = (self.value(&b.pointer)?, self.integer(&b.size)?);
                let (p, q) = (p.pointer(), q.pointer());
                let (x, y) = (p.offset().value, q.offset().value);
                let other = p.region().eq(q.region()).not();
                Bool::or(&[&other, &m.le(0), &n.le(0), &(&x + &m).le(&y), &(&y + &n).le(&x)])
            }
            Truth::Holds(h) => self.part_is_there(h)?,
            Truth::Waits(w) => self.has_noted(w),
            Truth::Applied(it) => self.applied(it)?.as_bool().expect("a truth value"),
            Truth::Again(args) => self.again(args)?.as_bool().expect("a truth value"),
        })
    }

    fn guarded(&self, condition: &Bool, needs: Bool) {
        if needs.as_bool() != Some(true) {
            self.need(condition.implies(&needs));
        }
    }
}

/// The unknown arguments of a function, with the memory they are about.
pub(crate) struct Arguments {
    pub terms: Vec<Term>,
    pub memory: Memory,
}

/// `params`: the name, the type, and what a reference refers to.
pub(crate) fn arguments<'p>(
    symbols: &Symbols,
    params: impl IntoIterator<Item = (&'p str, &'p Type, Option<&'p Refers>)>,
) -> Encoded<Arguments> {
    let mut memory = Memory::default();
    let mut terms = vec![];
    for (name, ty, refers) in params {
        let Some(refers) = refers else {
            terms.push(
                Term::fresh(name, ty, symbols).map_err(|e| format!("parameter {name}: {e}"))?,
            );
            continue;
        };
        let (size, align) = extent(symbols.package, &refers.ty)?;
        if refers.what != Referred::Object {
            let n = memory.own.len();
            memory.own.insert(n, Own::new(size, align));
            terms.push(Term::Ptr(pointer::Pointer::to(pointer::Base::Own(n))));
            continue;
        }
        let parts = parts(symbols.package, &refers.ty);
        let known = Known {
            room: size,
            align,
            filled: parts.iter().map(|p| (p.offset, p.size)).collect(),
            ..Known::default()
        };
        let region = symbols.region_of(name, known);
        for part in parts.iter().filter(|p| p.ty == Type::Bool) {
            let at = region.start.plus(&part.offset.into());
            symbols.learn(symbols.byte(&region, &at.value).le(1));
        }
        let mut pointer = pointer::Pointer::to(pointer::Base::Given(region.clone()));
        pointer.ways[0].offset = region.start.clone();
        terms.push(Term::Ptr(pointer));
    }
    Ok(Arguments { terms, memory })
}

/// The size and alignment of an object.
pub(crate) fn extent(package: &Package, ty: &Type) -> Encoded<(u64, u64)> {
    let size = ty.size(package).filter(|size| *size > 0);
    let size = size.ok_or_else(|| format!("a reference to an object of type {ty}"))?;
    let align = match ty {
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name);
            def.and_then(|t| t.layout).map_or(1, |l| l.align)
        }
        _ if size.is_power_of_two() => size,
        _ => 1,
    };
    Ok((size, align.max(1)))
}

/// A part of an object that always has a value.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Filled {
    pub offset: u64,
    pub size: u64,
    pub ty: Type,
}

/// All of them. Fields that share their bytes are left out, and so are arrays:
/// not all of their elements need to have a value.
pub(crate) fn parts(package: &Package, ty: &Type) -> Vec<Filled> {
    match ty {
        Type::Bool | Type::Bv(_) | Type::Ptr => {
            let size = ty.size(package);
            size.map(|size| Filled { offset: 0, size, ty: ty.clone() }).into_iter().collect()
        }
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name).expect("validated");
            let fields = def.sole_fields(package).into_iter();
            let inside = fields.filter_map(|f| Some((f.offset?, parts(package, &f.ty))));
            let moved = inside.flat_map(|(at, all)| {
                all.into_iter().map(move |p| Filled { offset: at + p.offset, ..p })
            });
            moved.collect()
        }
        _ => vec![],
    }
}

/// Whether an object can be there.
pub(crate) fn valid_place(
    symbols: &Symbols,
    memory: &Memory,
    pointer: &pointer::Pointer,
    ty: &Type,
) -> Encoded<Bool> {
    let (size, align) = extent(symbols.package, ty)?;
    let nat = |n: u64| Nat::constant(64, &n.into());
    let there = [
        memory.live(pointer),
        memory.in_bounds(pointer, &nat(size)),
        memory.aligned(pointer, &nat(align), symbols)?,
    ];
    Ok(encode::all(&there))
}

/// Whether all parts of an object that need a value have one.
pub(crate) fn valid_contents(
    symbols: &Symbols,
    memory: &Memory,
    pointer: &pointer::Pointer,
    ty: &Type,
) -> Encoded<Bool> {
    let mut all = vec![];
    for part in parts(symbols.package, ty) {
        let place = pointer.add(&Nat::constant(64, &part.offset.into()), symbols);
        all.push(memory.initialized(&place, &Int::from_u64(part.size), symbols));
        if part.ty == Type::Bool
            && let Term::Nat(n) = memory.load(&place, &Type::Bv(8), symbols)?.value
        {
            all.push(n.value.le(1));
        }
    }
    all.retain(|b| b.as_bool() != Some(true));
    Ok(encode::all(&all))
}

// As values

/// What the names in a contract or a claim stand for, in one run.
pub(crate) struct Given<'a> {
    pub args: &'a [Value],
    pub result: Option<&'a Value>,
    pub inside: Option<Inside<'a, Computed<Value>>>,
    /// The memory when the function is called, and when it is done.
    pub before: &'a Store,
    pub after: &'a Store,
    places: RefCell<Vec<(u32, BigInt)>>,
    /// Terms of sums that may still be added up, and uses of definitions by
    /// themselves.
    left: Cell<u64>,
    /// Definitions that use themselves, with what they were given.
    frames: RefCell<Vec<(Arc<Recursive>, Vec<Value>)>>,
}

/// Fails if it takes too long, or if something is not there: see [`missing`].
pub(crate) type Computed<T> = Result<T, String>;

/// How deep definitions that use themselves may get on the way to an answer,
/// in expressions inside of expressions. Each takes some of the stack.
pub(crate) const DEEPEST: u32 = 800;

const NO_BYTE: &str = "it is about a byte that is not there";
const NO_VALUE: &str = "it is about a field without a value";

/// Whether something could not be computed because it is not there. Nothing
/// holds about such a thing.
pub(crate) fn missing(error: &str) -> bool {
    error == NO_BYTE || error == NO_VALUE
}

impl<'a> Given<'a> {
    pub fn new(args: &'a [Value], before: &'a Store, after: &'a Store) -> Self {
        let left = Cell::new(1 << 20);
        let places = RefCell::default();
        let frames = RefCell::default();
        Given { args, result: None, inside: None, before, after, places, left, frames }
    }

    fn store(&self, when: Moment) -> &'a Store {
        match when {
            Moment::Before => self.before,
            Moment::After => self.after,
        }
    }

    pub fn pointer(&self, v: &Expr) -> Computed<Pointer> {
        match self.compute(v)? {
            Value::Ptr(pointer) => Ok(pointer),
            _ => unreachable!("resolved"),
        }
    }

    pub fn count(&self, n: &Number) -> Computed<BigInt> {
        Ok(match n {
            Number::Constant(n) => n.clone(),
            Number::Of { signed: with_sign, value: v, .. } => match self.compute(v)? {
                Value::Bv(width, bits) if *with_sign => signed(width, &bits),
                Value::Bv(_, bits) => bits.into(),
                _ => unreachable!("resolved"),
            },
            Number::Unbounded(v) => match self.compute(v)? {
                Value::Int(i) => i,
                _ => unreachable!("resolved"),
            },
            Number::Add(a, b) => self.count(a)? + self.count(b)?,
            Number::Subtract(a, b) => self.count(a)? - self.count(b)?,
            Number::Multiply(a, b) => self.count(a)? * self.count(b)?,
            Number::Divide(a, by) => {
                let a = self.count(a)?;
                let rest = remainder(&a, by);
                (a - rest) / by
            }
            Number::Remainder(a, by) => remainder(&self.count(a)?, by),
            Number::If(c, a, b) => self.count(if self.holds(c)? { a } else { b })?,
            Number::Bound(name) => {
                let places = self.places.borrow();
                places.iter().rev().find(|(n, _)| n == name).expect("inside its sum").1.clone()
            }
            Number::Sum { name, count, value } => {
                let count = self.count(count)?;
                let (mut sum, mut place) = (BigInt::ZERO, BigInt::ZERO);
                while place < count {
                    let left = self.left.get().checked_sub(1);
                    self.left.set(left.ok_or("a sum is too long to be added up")?);
                    self.places.borrow_mut().push((*name, place.clone()));
                    let term = self.count(value);
                    self.places.borrow_mut().pop();
                    sum += term?;
                    place += 1;
                }
                sum
            }
            Number::Position(count) => self.position(count)?,
            Number::Applied(_) | Number::Again(_) => match self.applied(match n {
                Number::Applied(it) => Ok((&it.of, &it.args)),
                Number::Again(args) => Err(&**args),
                _ => unreachable!("see above"),
            })? {
                Value::Int(i) => i,
                _ => unreachable!("resolved"),
            },
        })
    }

    fn object(&self, of: &Object) -> Computed<Pointer> {
        let mut pointer = self.pointer(&of.pointer)?;
        pointer.offset = pointer.offset.wrapping_add(of.offset);
        Ok(pointer)
    }

    fn position(&self, count: &Count) -> Computed<BigInt> {
        let pointer = self.object(&count.of)?;
        let store = self.store(count.when);
        if let value::Base::Own(_) = pointer.base {
            return Given::new(&[Value::Ptr(pointer)], store, store).count(&count.is.rest);
        }
        let ghost = store.ghost(&pointer, &count.of.ty);
        Ok(ghost.ok_or("a position that is not known")?.counts[count.index].clone())
    }

    /// Whether memory has these bytes of a stream.
    fn has_part(&self, h: &Holds) -> Computed<bool> {
        let (size, from, to) =
            (self.count(&h.bytes.size)?, self.count(&h.from)?, self.count(&h.to)?);
        let many = &to - &from;
        if if h.ring { many > size } else { many != size } {
            return Ok(false);
        }
        if size.sign() != Sign::Plus {
            return Ok(true);
        }
        // All of the memory has to be there, however little it holds.
        let (of, pointer) = (self.object(&h.of)?, self.pointer(&h.bytes.pointer)?);
        let store = self.store(h.bytes.when);
        let there = |n| store.read(&pointer, n).is_some();
        if !u64::try_from(&size).is_ok_and(there) {
            return Ok(false);
        }
        if many.sign() != Sign::Plus {
            return Ok(true);
        }
        let ghost = store.ghost(&of, &h.of.ty).ok_or("a stream that is not known")?;
        let mut number = from.clone();
        while number < to {
            let left = self.left.get().checked_sub(1);
            self.left.set(left.ok_or("too many bytes to compare")?);
            let far = if h.ring { remainder(&number, &size) } else { &number - &from };
            let at = u64::try_from(far + pointer.offset).ok();
            let Some(at) = at else { return Ok(false) };
            let place = Pointer { base: pointer.base.clone(), offset: at };
            let wanted = ghost.stream.get(&number).ok_or("a byte of a stream that is not known")?;
            if store.load(&place, &Type::Bv(8))? != Some(Value::bv(8, *wanted)) {
                return Ok(false);
            }
            number += 1;
        }
        Ok(true)
    }

    fn given(&self, arg: &Argument) -> Computed<Value> {
        Ok(match arg {
            Argument::Number(n) => Value::Int(self.count(n)?),
            Argument::Truth(t) => Value::Bool(self.holds(t)?),
            Argument::Value(v) => self.compute(v)?,
        })
    }

    /// A definition that uses itself, or the one that is being computed with
    /// something else.
    fn applied(
        &self,
        it: Result<(&Arc<Recursive>, &Vec<Argument>), &[Argument]>,
    ) -> Computed<Value> {
        let args = it.map_or_else(|args| args, |(_, args)| args);
        let args = args.iter().map(|a| self.given(a)).collect::<Computed<Vec<_>>>()?;
        let (of, slots) = match it {
            Ok((of, _)) => (of.clone(), args),
            Err(_) => {
                let frames = self.frames.borrow();
                let (of, old) = frames.last().expect("resolved");
                let mut args = args.into_iter();
                let slots = of.slots.iter().zip(old).map(|(slot, old)| match slot {
                    Slot::Pointer(_) | Slot::Size => old.clone(),
                    _ => args.next().expect("resolved"),
                });
                (of.clone(), slots.collect())
            }
        };
        let deep = self.frames.borrow().iter().map(|(of, _)| of.depth).sum::<u32>();
        let left = self.left.get().checked_sub(1).filter(|_| deep < DEEPEST);
        let long = || format!("the definition `{}` uses itself too often to be computed", of.name);
        self.left.set(left.ok_or_else(long)?);
        self.frames.borrow_mut().push((of.clone(), slots));
        let found = match &of.body {
            Body::Number(n) => self.count(n).map(Value::Int),
            Body::Truth(t) => self.holds(t).map(Value::Bool),
        };
        self.frames.borrow_mut().pop();
        match found? {
            // Numbers can grow very fast here.
            Value::Int(i) if i.bits() > limits::BITS => Err(long()),
            found => Ok(found),
        }
    }

    pub fn compute(&self, v: &Expr) -> Computed<Value> {
        Ok(match v {
            Expr::Param(i) => self.args[*i].clone(),
            Expr::Slot(n) => self.frames.borrow().last().expect("resolved").1[*n].clone(),
            Expr::Result => self.result.expect("resolved").clone(),
            Expr::Local(_) | Expr::Held(..) => self.inside.expect("resolved")(v)?,
            Expr::Element(sequence, place) => {
                let (size, place) = (self.count(&sequence.size)?, self.count(place)?);
                if place.sign() == Sign::Minus || place >= size {
                    return Ok(Value::bv(8, 0u8));
                }
                let mut pointer = self.pointer(&sequence.pointer)?;
                if pointer.base == value::Base::Null {
                    return Ok(Value::bv(8, 0u8));
                }
                let at = u64::try_from(place + pointer.offset).ok();
                pointer.offset = at.ok_or(NO_BYTE)?;
                let byte = self.store(sequence.when).load(&pointer, &Type::Bv(8))?;
                byte.ok_or(NO_BYTE)?
            }
            Expr::Load(load) => {
                let mut pointer = self.pointer(&load.pointer)?;
                pointer.offset = pointer.offset.wrapping_add(load.offset);
                let stored = if load.ty == Type::Bool { &Type::Bv(8) } else { &load.ty };
                let found = self.store(load.when).load(&pointer, stored)?;
                match (&load.ty, found.ok_or(NO_VALUE)?) {
                    (Type::Bool, Value::Bv(_, n)) if n > BigUint::from(1u8) => {
                        return Err(NO_VALUE.into());
                    }
                    (Type::Bool, Value::Bv(_, n)) => Value::Bool(n.bits() > 0),
                    (_, value) => value,
                }
            }
            Expr::Moved(pointer, by) => {
                let mut pointer = self.pointer(pointer)?;
                let by = remainder(&self.count(by)?, &(BigInt::from(1) << 64));
                let by = u64::try_from(by).expect("wrapped around");
                pointer.offset = pointer.offset.wrapping_add(by);
                Value::Ptr(pointer)
            }
            Expr::Field(record, field) => match self.compute(record)? {
                Value::Rec(_, fields) => {
                    fields.into_iter().find(|(f, _)| f == field).expect("resolved").1
                }
                _ => unreachable!("resolved"),
            },
            Expr::Truth(t) => Value::Bool(self.holds(t)?),
            Expr::Whole(n) => Value::Int(self.count(n)?),
            Expr::Wrap(width, n) => {
                let rest = remainder(&self.count(n)?, &(BigInt::from(1) << *width));
                Value::Bv(*width, rest.to_biguint().expect("not negative"))
            }
        })
    }

    pub fn holds(&self, t: &Truth) -> Computed<bool> {
        Ok(match t {
            Truth::Constant(b) => *b,
            Truth::Of(v) => self.compute(v)? == Value::Bool(true),
            Truth::Not(a) => !self.holds(a)?,
            Truth::And(a, b) => self.holds(a)? && self.holds(b)?,
            Truth::Or(a, b) => self.holds(a)? || self.holds(b)?,
            Truth::Same(a, b) => self.compute(a)? == self.compute(b)?,
            Truth::Compare(how, a, b) => {
                let order = self.count(a)?.cmp(&self.count(b)?);
                match how {
                    Comparison::Equal => order.is_eq(),
                    Comparison::NotEqual => order.is_ne(),
                    Comparison::Less => order.is_lt(),
                    Comparison::LessEqual => order.is_le(),
                    Comparison::Greater => order.is_gt(),
                    Comparison::GreaterEqual => order.is_ge(),
                }
            }
            Truth::Readable(bytes) => {
                let count = self.count(&bytes.size)?;
                if count.sign() != Sign::Plus {
                    return Ok(true);
                }
                let pointer = self.pointer(&bytes.pointer)?;
                let count = u64::try_from(count).ok();
                count.is_some_and(|n| self.store(bytes.when).is_written(&pointer, n))
            }
            Truth::Writable(bytes) => {
                let count = self.count(&bytes.size)?;
                if count.sign() != Sign::Plus {
                    return Ok(true);
                }
                let pointer = self.pointer(&bytes.pointer)?;
                let count = u64::try_from(count).ok();
                !pointer.is_constant()
                    && count.is_some_and(|n| self.store(bytes.when).read(&pointer, n).is_some())
            }
            Truth::Apart(a, b) => {
                let (m, n) = (self.count(&a.size)?, self.count(&b.size)?);
                let (p, q) = (self.pointer(&a.pointer)?, self.pointer(&b.pointer)?);
                p.base != q.base
                    || m.sign() != Sign::Plus
                    || n.sign() != Sign::Plus
                    || m + p.offset <= q.offset.into()
                    || n + q.offset <= p.offset.into()
            }
            Truth::Holds(h) => self.has_part(h)?,
            Truth::Waits(w) => {
                let known = self.after.claims.iter().find(|c| c.is == *w);
                let known = known.ok_or("what a function did about a wake-up")?;
                if w.nobody { known.nobody } else { known.waits }
            }
            Truth::Applied(it) => self.applied(Ok((&it.of, &it.args)))? == Value::Bool(true),
            Truth::Again(args) => self.applied(Err(args))? == Value::Bool(true),
        })
    }
}

/// Never negative, for a positive divisor.
fn remainder(n: &BigInt, by: &BigInt) -> BigInt {
    ((n % by) + by) % by
}

/// Whether the caller did its part.
pub(crate) fn required(
    package: &Package,
    contracts: &Contracts,
    c: &Contract,
    args: &[Value],
    store: &Store,
) -> Computed<bool> {
    let given = Given::new(args, store, store);
    for (p, arg) in c.params.iter().zip(args) {
        if let (Some(refers), Value::Ptr(pointer)) = (&p.refers, arg)
            && !store.has_place(package, pointer, &refers.ty)
        {
            return Ok(false);
        }
        if let (Some(Refers { ty, what: Referred::Object }), Value::Ptr(pointer)) = (&p.refers, arg)
            && !store.has_contents(package, pointer, ty)
        {
            return Ok(false);
        }
    }
    let by = contracts.task(c);
    let counts = |r: &&Rule| crate::shared::counts(package, contracts, c, r, by);
    let rules = c.given.iter().filter(counts).map(|r| &r.truth);
    rules
        .chain(c.requires.iter().map(|(_, t)| t))
        .try_fold(true, |all, t| Ok(all && given.holds(t)?))
}

/// Whether a contract or claim is about bytes, sums or remainders, which are
/// encoded with whole numbers.
pub(crate) fn needs_whole<'a>(truths: impl IntoIterator<Item = &'a Truth>) -> bool {
    let mut found = false;
    for t in truths {
        visit(Part::Truth(t), &mut |part| {
            found |= matches!(
                part,
                Part::Truth(
                    Truth::Readable(..)
                        | Truth::Writable(..)
                        | Truth::Apart(..)
                        | Truth::Holds(_)
                        | Truth::Waits(_)
                        | Truth::Applied(_)
                ) | Part::Value(Expr::Element(..) | Expr::Load(..) | Expr::Moved(..))
                    | Part::Number(
                        Number::Divide(..)
                            | Number::Remainder(..)
                            | Number::Sum { .. }
                            | Number::Position(_)
                            | Number::Applied(_)
                    )
            );
        });
    }
    found
}

pub(crate) fn contract_needs_whole(c: &Contract) -> bool {
    let rules = c.given.iter().chain(&c.kept).map(|r: &Rule| &r.truth);
    let requires = c.requires.iter().map(|(_, t)| t).chain(rules);
    let results: Vec<Truth> = c.cases.iter().filter_map(|case| outcome(&case.outcome)).collect();
    needs_whole(requires.chain(c.cases.iter().map(|case| &case.when)).chain(&results))
}

/// The condition or value of an outcome, in a form that can be looked through.
fn outcome(o: &Outcome) -> Option<Truth> {
    match o {
        Outcome::Returns(v) => Some(Truth::Of(v.clone().into())),
        Outcome::Such(t) => Some(t.clone()),
        Outcome::Raises(_) | Outcome::Unspecified => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Part<'a> {
    Truth(&'a Truth),
    Value(&'a Expr),
    Number(&'a Number),
}

/// Calls `see` with a part of a contract and everything inside it.
pub(crate) fn visit<'a>(part: Part<'a>, see: &mut dyn FnMut(Part<'a>)) {
    fn given(args: &[Argument]) -> impl Iterator<Item = Part<'_>> {
        args.iter().map(|a| match a {
            Argument::Number(n) => Part::Number(n),
            Argument::Truth(t) => Part::Truth(t),
            Argument::Value(v) => Part::Value(v),
        })
    }
    fn definition(of: &Recursive) -> [Part<'_>; 2] {
        let body = match &of.body {
            Body::Number(n) => Part::Number(n),
            Body::Truth(t) => Part::Truth(t),
        };
        [Part::Number(&of.decreases), body]
    }
    see(part);
    let inside: Vec<Part> = match part {
        Part::Truth(t) => match t {
            Truth::Constant(_) => vec![],
            Truth::Of(v) => vec![Part::Value(v)],
            Truth::Not(a) => vec![Part::Truth(a)],
            Truth::And(a, b) | Truth::Or(a, b) => vec![Part::Truth(a), Part::Truth(b)],
            Truth::Same(a, b) => vec![Part::Value(a), Part::Value(b)],
            Truth::Compare(_, a, b) => vec![Part::Number(a), Part::Number(b)],
            Truth::Readable(b) | Truth::Writable(b) => {
                vec![Part::Value(&b.pointer), Part::Number(&b.size)]
            }
            Truth::Apart(a, b) => vec![
                Part::Value(&a.pointer),
                Part::Number(&a.size),
                Part::Value(&b.pointer),
                Part::Number(&b.size),
            ],
            Truth::Holds(h) => vec![
                Part::Value(&h.bytes.pointer),
                Part::Number(&h.bytes.size),
                Part::Value(&h.of.pointer),
                Part::Number(&h.from),
                Part::Number(&h.to),
            ],
            Truth::Waits(w) => vec![Part::Truth(&w.condition), Part::Value(&w.flag.pointer)],
            Truth::Applied(it) => given(&it.args).chain(definition(&it.of)).collect(),
            Truth::Again(args) => given(args).collect(),
        },
        Part::Value(v) => match v {
            Expr::Param(_) | Expr::Result | Expr::Local(_) | Expr::Held(..) | Expr::Slot(_) => {
                vec![]
            }
            Expr::Element(s, n) => {
                vec![Part::Value(&s.pointer), Part::Number(&s.size), Part::Number(n)]
            }
            Expr::Field(v, _) => vec![Part::Value(v)],
            Expr::Load(load) => vec![Part::Value(&load.pointer)],
            Expr::Moved(v, n) => vec![Part::Value(v), Part::Number(n)],
            Expr::Truth(t) => vec![Part::Truth(t)],
            Expr::Wrap(_, n) | Expr::Whole(n) => vec![Part::Number(n)],
        },
        Part::Number(n) => match n {
            Number::Constant(_) | Number::Bound(_) => vec![],
            Number::Of { value: v, .. } | Number::Unbounded(v) => vec![Part::Value(v)],
            Number::Add(a, b) | Number::Subtract(a, b) | Number::Multiply(a, b) => {
                vec![Part::Number(a), Part::Number(b)]
            }
            Number::Divide(a, _) | Number::Remainder(a, _) => vec![Part::Number(a)],
            Number::If(c, a, b) => vec![Part::Truth(c), Part::Number(a), Part::Number(b)],
            Number::Sum { count, value, .. } => vec![Part::Number(count), Part::Number(value)],
            Number::Position(p) => vec![Part::Value(&p.of.pointer)],
            Number::Applied(it) => given(&it.args).chain(definition(&it.of)).collect(),
            Number::Again(args) => given(args).collect(),
        },
    };
    inside.into_iter().for_each(|part| visit(part, see));
}

/// The bytes that a function relies on having been written.
pub(crate) fn reads(c: &Contract) -> Vec<&Bytes> {
    let mut found = vec![];
    let rules = c.given.iter().map(|r| &r.truth);
    for t in rules.chain(c.requires.iter().map(|(_, t)| t)) {
        visit(Part::Truth(t), &mut |part| match part {
            Part::Truth(Truth::Readable(bytes)) => found.push(&**bytes),
            Part::Truth(Truth::Holds(h)) if !h.ring => found.push(&h.bytes),
            _ => {}
        });
    }
    found
}

/// In how many places a definition uses itself.
pub(crate) fn again_count(of: &Recursive) -> usize {
    let mut found = 0;
    let body = match &of.body {
        Body::Number(n) => Part::Number(n),
        Body::Truth(t) => Part::Truth(t),
    };
    let mut others = 0;
    visit(body, &mut |part| match part {
        Part::Number(Number::Again(_)) | Part::Truth(Truth::Again(_)) => found += 1,
        // Those inside of it belong to another one.
        Part::Number(Number::Applied(it)) => others += again_count(&it.of),
        Part::Truth(Truth::Applied(it)) => others += again_count(&it.of),
        _ => {}
    });
    found - others.min(found)
}

// The contract itself

/// A fault in a contract, whatever the code does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    pub at: Place,
    pub what: Fault,
    /// Inputs that show it.
    pub example: Option<Vec<Value>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fault {
    /// No case says what happens.
    NotExhaustive,
    /// Two cases apply at once. Counted from 0.
    Overlap(usize, usize),
    /// The case never applies.
    Unreachable(usize),
    /// No caller can meet what it requires.
    Impossible,
    /// Any implementation that returns satisfies it.
    Trivial,
    /// The solver could not tell.
    Undecided(String),
}

impl Fault {
    /// Others are worth a look, but do no harm.
    pub fn is_error(&self) -> bool {
        !matches!(self, Fault::Unreachable(_) | Fault::Trivial)
    }
}

fn unknowns(symbols: &Symbols, c: &Contract) -> Encoded<Arguments> {
    arguments(symbols, c.params.iter().map(|p| (p.name.as_str(), &p.ty, p.refers.as_ref())))
}

/// The conditions of a contract as terms: what it requires, and when each case
/// applies.
fn conditions(
    symbols: &Symbols,
    c: &Contract,
    args: &Arguments,
) -> Encoded<(Vec<Bool>, Vec<Bool>)> {
    let scope = Scope::new(symbols, &args.terms).in_memory(&args.memory, &args.memory);
    let rules = c.given.iter().map(|r| &r.truth);
    let requires = rules.chain(c.requires.iter().map(|(_, t)| t));
    let requires = requires.map(|t| scope.truth(t)).collect::<Encoded<_>>()?;
    let cases = c.cases.iter().map(|case| scope.truth(&case.when)).collect::<Encoded<_>>()?;
    Ok((requires, cases))
}

/// Whether contracts are encoded with whole numbers, given what the functions
/// around them need.
fn symbols<'a>(package: &'a Package, c: &Contract) -> Symbols<'a> {
    let pointers = c.params.iter().any(|p| has_pointer(package, &p.ty));
    Symbols::new(package, pointers || contract_needs_whole(c))
}

pub(crate) fn has_pointer(package: &Package, ty: &Type) -> bool {
    match ty {
        Type::Ptr => true,
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name).expect("validated");
            def.fields.iter().any(|f| has_pointer(package, &f.ty))
        }
        _ => false,
    }
}

/// There are values, but no way to show them.
const UNREADABLE: &str = "the solver's answer could not be read";

/// Asks for values that make all of these true. With pointers and sums, small
/// ones are easier to read, and only they are sure to be right.
fn example(
    symbols: &Symbols,
    these: &[&Bool],
    args: &[Term],
    options: &Options,
) -> Result<Option<Vec<Value>>, String> {
    let facts = symbols.facts();
    let query = Query::new(facts.iter().chain(these.iter().copied()));
    let answer = query.ask(options.limits);
    if options.cross_check && !matches!(answer, Answer::Unknown(_)) {
        let found = matches!(answer, Answer::Satisfiable(_));
        match query.ask_cvc5(options.limits) {
            Ok(Some(other)) if other == found => {}
            Ok(Some(_)) => return Err("internal error: Z3 and cvc5 disagree".into()),
            Ok(None) => return Err("cvc5 gave no answer".into()),
            Err(error) => return Err(error.to_string()),
        }
    }
    let model = match answer {
        Answer::Unsatisfiable => return Ok(None),
        Answer::Unknown(reason) => return Err(reason),
        Answer::Satisfiable(model) => model,
    };
    let read = |model: &Model| args.iter().map(|a| a.value(model)).collect::<Option<Vec<_>>>();
    for small in symbols.small() {
        let all = facts.iter().chain(these.iter().copied()).chain(&small);
        if let Answer::Satisfiable(model) = Query::new(all).ask(options.limits)
            && let Some(values) = read(&model)
        {
            return Ok(Some(values));
        }
    }
    read(&model).map(Some).ok_or_else(|| UNREADABLE.into())
}

/// Examines a contract without any code.
pub fn examine(package: &Package, c: &Contract, options: &Options) -> Vec<Problem> {
    let symbols = symbols(package, c);
    let encoded = unknowns(&symbols, c)
        .and_then(|args| conditions(&symbols, c, &args).map(|(r, cases)| (args, r, cases)));
    let (args, requires, cases) = match encoded {
        Ok(encoded) => encoded,
        Err(reason) => {
            return vec![Problem { at: c.at, what: Fault::Undecided(reason), example: None }];
        }
    };
    // `Some` with inputs if they can all be true at once.
    let possible = |conditions: &[&Bool]| {
        let all: Vec<&Bool> = requires.iter().chain(conditions.iter().copied()).collect();
        example(&symbols, &all, &args.terms, options)
    };
    let used = symbols.uses.borrow().definitions();
    if let Some(Err(why)) =
        used.iter().map(|d| recursive::ends(package, d, options)).find(Result::is_err)
    {
        return vec![Problem { at: c.at, what: Fault::Undecided(why), example: None }];
    }
    let store = Store::of(package, c);

    let mut problems = vec![];
    let mut add = |at, what, example| problems.push(Problem { at, what, example });
    match possible(&[]) {
        Ok(Some(_)) => {}
        Ok(None) => {
            // Everything below would be true of no input at all.
            add(c.requires.first().map_or(c.at, |r| r.0), Fault::Impossible, None);
            return problems;
        }
        // That there are some is enough.
        Err(reason) if reason == UNREADABLE => {}
        Err(reason) => add(c.at, Fault::Undecided(reason), None),
    }
    // Examples are confirmed by the other reading of the contract.
    let confirmed = |values: &[Value], test: &dyn Fn(&[bool]) -> bool| {
        let given = Given::new(values, &store, &store);
        let applies = c.cases.iter().map(|case| given.holds(&case.when));
        required(package, &Contracts::new(), c, values, &store) == Ok(true)
            && applies.collect::<Computed<Vec<bool>>>().is_ok_and(|applies| test(&applies))
    };
    let mismatch = || Fault::Undecided("internal error: the solver's example is wrong".into());

    match possible(&[&Bool::or(&cases).not()]) {
        Ok(None) => {}
        Ok(Some(v)) if confirmed(&v, &|a| !a.contains(&true)) => {
            add(c.at, Fault::NotExhaustive, Some(v));
        }
        Ok(Some(_)) => add(c.at, mismatch(), None),
        Err(reason) => add(c.at, Fault::Undecided(reason), None),
    }
    for (i, case) in c.cases.iter().enumerate() {
        match possible(&[&cases[i]]) {
            Ok(Some(_)) => {}
            Ok(None) => add(case.at, Fault::Unreachable(i), None),
            Err(reason) if reason == UNREADABLE => {}
            Err(reason) => add(case.at, Fault::Undecided(reason), None),
        }
        for j in 0..i {
            match possible(&[&cases[j], &cases[i]]) {
                Ok(None) => {}
                Ok(Some(v)) if confirmed(&v, &|a| a[i] && a[j]) => {
                    add(case.at, Fault::Overlap(j, i), Some(v));
                }
                Ok(Some(_)) => add(case.at, mismatch(), None),
                Err(reason) => add(case.at, Fault::Undecided(reason), None),
            }
        }
    }
    let says_something = c.cases.iter().zip(&cases);
    let says_something: Vec<Bool> = says_something
        .filter(|(case, _)| case.outcome != Outcome::Unspecified)
        .map(|(_, when)| when.clone())
        .collect();
    match possible(&[&encode::any(&says_something)]) {
        Ok(Some(_)) => {}
        // One may well assume of something only that it returns.
        Err(reason) if reason == UNREADABLE => {}
        Ok(None) if c.assumed.is_some() => {}
        Ok(None) => add(c.at, Fault::Trivial, None),
        Err(reason) => add(c.at, Fault::Undecided(reason), None),
    }
    problems
}

/// Inputs with the result that the contract asks for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sample {
    pub case: usize,
    pub inputs: Vec<Value>,
    /// `None` if the contract leaves it open.
    pub result: Option<Result<Value, String>>,
}

/// Some inputs for each case, small and simple ones if there are any.
pub fn samples(package: &Package, c: &Contract, options: &Options) -> Vec<Sample> {
    const EACH: usize = 2;
    /// Combinations tried before the solver is asked.
    const TRIES: usize = 50_000;

    let mut leaves = vec![];
    for p in &c.params {
        match &p.refers {
            Some(Refers { ty, what: Referred::Object }) => {
                // The solver finds values for others.
                let all: u64 = parts(package, ty).iter().map(|p| p.size).sum();
                let simple = extent(package, ty).is_ok_and(|(size, _)| all == size);
                parts(package, ty).into_iter().for_each(|p| leaves.push(p.ty));
                if !simple {
                    leaves.push(Type::Unit);
                }
            }
            Some(_) => {}
            None => find_leaves(package, &p.ty, &mut leaves),
        }
    }
    let constants = constants(c);
    let store = Store::of(package, c);
    let mut pools: Vec<Vec<Value>> =
        leaves.iter().map(|ty| simple_values(ty, &constants)).collect();
    if leaves.contains(&Type::Ptr) {
        // A number may say how many bytes there are.
        for (pool, ty) in pools.iter_mut().zip(&leaves) {
            if let Type::Bv(width) = ty {
                let lengths = [8u8, 3, 1, 0, 2].map(|n| Value::bv(*width, n));
                pool.retain(|v| !lengths.contains(v));
                pool.splice(0..0, lengths);
            }
        }
    }
    let total = pools.iter().try_fold(1usize, |n, p| n.checked_mul(p.len())).unwrap_or(usize::MAX);
    let mut found: Vec<Vec<Sample>> = vec![vec![]; c.cases.len()];
    let sample = |case: usize, inputs: Vec<Value>| {
        let result = match &c.cases[case].outcome {
            Outcome::Returns(v) => Some(Ok(Given::new(&inputs, &store, &store).compute(v)?)),
            Outcome::Raises(kind) => Some(Err(kind.clone())),
            Outcome::Such(_) | Outcome::Unspecified => None,
        };
        Ok::<_, String>(Sample { case, inputs, result })
    };
    if pools.iter().all(|p| !p.is_empty()) {
        for n in 0..total.min(TRIES) {
            let mut rest = n;
            let mut chosen = pools.iter().map(|pool| {
                let value = pool[rest % pool.len()].clone();
                rest /= pool.len();
                value
            });
            let mut places = 0;
            let inputs = c.params.iter().zip(1..).map(|(p, id)| match &p.refers {
                Some(Refers { ty, what: Referred::Object }) => {
                    object(package, ty, 100 + id, &mut chosen)
                }
                Some(_) => {
                    places += 1;
                    Value::Ptr(Pointer { base: value::Base::Own(places - 1), offset: 0 })
                }
                None => assemble(package, &p.ty, &mut chosen),
            });
            let inputs: Vec<Value> = inputs.collect();
            if required(package, &Contracts::new(), c, &inputs, &store) != Ok(true) {
                continue;
            }
            let given = Given::new(&inputs, &store, &store);
            let case = c.cases.iter().position(|case| given.holds(&case.when) == Ok(true));
            if let Some(case) = case.filter(|i| found[*i].len() < EACH)
                && let Ok(sample) = sample(case, inputs)
            {
                found[case].push(sample);
            }
        }
    }
    let missing: Vec<usize> = (0..c.cases.len()).filter(|i| found[*i].is_empty()).collect();
    let symbols = symbols(package, c);
    if let Ok(args) = unknowns(&symbols, c)
        && let Ok((requires, cases)) = conditions(&symbols, c, &args)
    {
        let options = Options { cross_check: false, ..options.clone() };
        for case in missing {
            let all: Vec<&Bool> = requires.iter().chain([&cases[case]]).collect();
            if let Ok(Some(values)) = example(&symbols, &all, &args.terms, &options)
                && Given::new(&values, &store, &store).holds(&c.cases[case].when) == Ok(true)
                && let Ok(sample) = sample(case, values)
            {
                found[case].push(sample);
            }
        }
    }
    found.into_iter().flatten().collect()
}

/// The integers and truth values that a type is made of. Another part leaves
/// `Unit`, for which there are no simple values.
fn find_leaves(package: &Package, ty: &Type, into: &mut Vec<Type>) {
    match ty {
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name).expect("validated");
            def.fields.iter().for_each(|f| find_leaves(package, &f.ty, into));
        }
        other => into.push(other.clone()),
    }
}

fn assemble(package: &Package, ty: &Type, leaves: &mut dyn Iterator<Item = Value>) -> Value {
    match ty {
        Type::Rec(name) => {
            let def = package.types.iter().find(|t| t.name == *name).expect("validated");
            let fields = def.fields.iter();
            let fields = fields.map(|f| (f.name.clone(), assemble(package, &f.ty, leaves)));
            Value::Rec(name.clone(), fields.collect())
        }
        _ => leaves.next().expect("one for each leaf"),
    }
}

/// A pointer to an object that is made of these.
fn object(package: &Package, ty: &Type, id: u64, leaves: &mut dyn Iterator<Item = Value>) -> Value {
    let size = ty.size(package).expect("it has parts") as usize;
    let Value::Ptr(mut pointer) = Value::Ptr(Pointer::to_bytes(id, &vec![0; size])) else {
        unreachable!("just made")
    };
    let value::Base::Given(block) = &mut pointer.base else { unreachable!("just made") };
    let block = std::sync::Arc::make_mut(block);
    for part in parts(package, ty) {
        let at = part.offset as usize;
        let bytes = &mut block.bytes[at..at + part.size as usize];
        let number = match leaves.next().expect("one for each leaf") {
            Value::Bv(_, n) => n,
            Value::Bool(b) => BigUint::from(u8::from(b)),
            Value::Ptr(p) => {
                block.pointers.push((part.offset, p));
                BigUint::ZERO
            }
            _ => unreachable!("nothing else is in memory"),
        };
        let mut digits = number.to_bytes_le();
        digits.resize(bytes.len(), 0);
        if package.header.byte_order == ByteOrder::Big {
            digits.reverse();
        }
        bytes.iter_mut().zip(digits).for_each(|(b, d)| *b = Some(d));
    }
    Value::Ptr(pointer)
}

fn constants(c: &Contract) -> Vec<BigInt> {
    let mut found = vec![];
    let results: Vec<Truth> = c.cases.iter().filter_map(|case| outcome(&case.outcome)).collect();
    let requires = c.requires.iter().map(|(_, t)| t);
    for t in requires.chain(c.cases.iter().map(|case| &case.when)).chain(&results) {
        visit(Part::Truth(t), &mut |part| {
            if let Part::Number(Number::Constant(n)) = part {
                found.push(n.clone());
            }
        });
    }
    let mut seen = std::collections::HashSet::new();
    found.retain(|n| seen.insert(n.clone()));
    found.truncate(12);
    found
}

/// Numbers that people can calculate with, then those around the constants of
/// the contract, then the largest ones.
fn simple_values(ty: &Type, constants: &[BigInt]) -> Vec<Value> {
    let numbers = || {
        let simple = [1000, 2500, 0, 1].map(BigInt::from);
        let near = constants.iter().flat_map(|c| [c.clone(), c + 1, c - 1]);
        simple.into_iter().chain(near)
    };
    let mut all: Vec<Value> = match ty {
        Type::Bool => vec![Value::Bool(false), Value::Bool(true)],
        Type::Int => numbers().map(Value::Int).collect(),
        Type::Ptr => {
            let data: [&[u8]; 3] = [&[0, 1, 242, 3, 244, 245, 246, 247], &[1, 2, 3], &[255]];
            let blocks = data.iter().zip(1..).map(|(bytes, id)| Pointer::to_bytes(id, bytes));
            blocks.chain([Pointer::NULL]).map(Value::Ptr).collect()
        }
        Type::Bv(width) => {
            let size = BigInt::from(1) << *width;
            let largest = &size - 1;
            let bits = numbers().chain([largest]).filter(|n| *n > -&size && *n < size).map(|n| {
                let positive = if n.sign() == Sign::Minus { n + &size } else { n };
                Value::Bv(*width, positive.to_biguint().unwrap_or(BigUint::ZERO))
            });
            bits.collect()
        }
        _ => vec![],
    };
    let mut kept: Vec<Value> = vec![];
    all.retain(|v| {
        let new = !kept.contains(v);
        if new {
            kept.push(v.clone());
        }
        new
    });
    all
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, LazyLock};

    use proptest::prelude::*;

    use super::*;

    /// The checksum as RFC 1071 describes it in words: the 16-bit words are
    /// added one by one, each overflow is added back in, and what is stored is
    /// the complement.
    fn rfc_1071(data: &[u8]) -> u16 {
        let sum = data.chunks(2).fold(0u16, |sum, word| {
            let word = u16::from_be_bytes([word[0], *word.get(1).unwrap_or(&0)]);
            let (sum, overflow) = sum.overflowing_add(word);
            sum + u16::from(overflow)
        });
        !sum
    }

    /// The proofs are only as good as the definitions in the chapter.
    #[test]
    fn the_checksum_chapter_means_what_the_rfc_says() {
        use stemma_spec::syntax::Item;
        use stemma_spec::{Place, chapter, parse, set::Set};
        let package =
            stemma_core::read_text(include_str!("../../../tests/core/loops.core")).unwrap();
        let text = include_str!("../../../docs/chapters/internet-checksum.md");
        let parts = chapter::read(text).unwrap();
        // The chapter's own words, but about a function that is in this package.
        let of = "contract minimaltcpip::internet_checksum(bytes: byte_view)";
        let (_, stated) = text.split_once(of).expect("the chapter has this contract");
        let stated = stated.split("```").next().unwrap();
        let stated = stated.replace("bytes.data_", "p").replace("bytes.length_", "n");
        let contract = format!("contract fixed.total(p: const uint8_t*, n: uint64)\n{stated}")
            .replace("returns uint16(", "returns uint32(");
        let mut items: Vec<_> = chapter::items(&parts)
            .filter(|item| matches!(item, Item::Define(_)))
            .map(|item| ((), item.clone()))
            .collect();
        items.push(((), parse(&contract, Place { line: 1, column: 1 }).unwrap().remove(0)));
        let set = Set::new(&items, &package).unwrap();
        let [(_, contract)] = &set.contracts[..] else { panic!("{set:?}") };
        let Outcome::Returns(result) = &contract.cases[0].outcome else { panic!("{contract:?}") };
        let stated = |data: &[u8]| {
            let pointer = Value::Ptr(value::Pointer::to_bytes(1, data));
            let args = [pointer, Value::bv(64, data.len() as u64)];
            let store = Store::of(&package, contract);
            assert_eq!(required(&package, &Contracts::new(), contract, &args, &store), Ok(true));
            Given::new(&args, &store, &store).compute(result).unwrap()
        };
        let compare = |data: &[u8]| {
            assert_eq!(stated(data), Value::bv(32, rfc_1071(data)), "{} bytes", data.len());
        };

        // The example in the RFC.
        let example = [0x00, 0x01, 0xf2, 0x03, 0xf4, 0xf5, 0xf6, 0xf7];
        assert_eq!(rfc_1071(&example), 0x220d);
        compare(&example);
        // Nothing, only zeros, and as much as there can be.
        for length in [0, 1, 2, 3, 65_534, 65_535] {
            compare(&vec![0; length]);
            compare(&vec![0xff; length]);
        }
        let mut runner = proptest::test_runner::TestRunner::default();
        let data = proptest::collection::vec(any::<u8>(), 0..200);
        let tried = runner.run(&data, |data| {
            compare(&data);
            Ok(())
        });
        tried.unwrap();
    }

    /// Parameters 0 and 1 have the same width, 2 has another one, 3 is
    /// unbounded.
    fn numbers(widths: [u32; 3]) -> impl Strategy<Value = Number> {
        let param = |i: usize| Expr::Param(i).into();
        let leaf = prop_oneof![
            any::<i64>().prop_map(|n| Number::Constant(n.into())),
            (-3i64..4).prop_map(|n| Number::Constant(n.into())),
            (0u32..40, -1i64..2)
                .prop_map(|(e, d)| { Number::Constant((BigInt::from(1) << e) + d) }),
            (0usize..3, any::<bool>()).prop_map(move |(i, signed)| Number::Of {
                signed,
                width: widths[i],
                value: param(i)
            }),
            Just(Number::Unbounded(param(3))),
        ];
        leaf.prop_recursive(4, 24, 2, |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(a, b)| Number::Add(a.into(), b.into())),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Number::Subtract(a.into(), b.into())),
                (inner.clone(), inner.clone())
                    .prop_map(|(a, b)| Number::Multiply(a.into(), b.into())),
                (inner.clone(), 1i64..100).prop_map(|(a, n)| Number::Divide(a.into(), n.into())),
                (inner.clone(), 1i64..100).prop_map(|(a, n)| Number::Remainder(a.into(), n.into())),
                (any::<bool>(), inner.clone(), inner.clone()).prop_map(|(c, a, b)| {
                    Number::If(Truth::Constant(c).into(), a.into(), b.into())
                }),
                (inner, any::<bool>(), 1u32..40).prop_map(|(a, signed, width)| Number::Of {
                    signed,
                    width,
                    value: Expr::Wrap(width, a).into()
                }),
            ]
        })
    }

    fn truths(widths: [u32; 3]) -> impl Strategy<Value = Truth> {
        use Comparison::*;
        let how = prop_oneof![
            Just(Equal),
            Just(NotEqual),
            Just(Less),
            Just(LessEqual),
            Just(Greater),
            Just(GreaterEqual)
        ];
        let compare = (how, numbers(widths), numbers(widths))
            .prop_map(|(how, a, b)| Truth::Compare(how, a, b));
        let same = Just(Truth::Same(Expr::Param(0).into(), Expr::Param(1).into()));
        prop_oneof![8 => compare, 1 => same, 1 => any::<bool>().prop_map(Truth::Constant)]
            .prop_recursive(2, 6, 2, |inner| {
                prop_oneof![
                    inner.clone().prop_map(|a| Truth::Not(a.into())),
                    (inner.clone(), inner.clone())
                        .prop_map(|(a, b)| Truth::And(a.into(), b.into())),
                    (inner.clone(), inner).prop_map(|(a, b)| Truth::Or(a.into(), b.into())),
                ]
            })
    }

    fn argument(width: u32) -> impl Strategy<Value = Value> {
        let edge = (any::<bool>(), 0u8..3).prop_map(move |(half, n)| {
            let range = BigUint::from(1u8) << width;
            Value::bv(width, if half { &range >> 1 } else { BigUint::ZERO } + &range + n - 1u8)
        });
        prop_oneof![edge, any::<u128>().prop_map(move |n| Value::bv(width, n))]
    }

    fn term(value: &Value, symbols: &Symbols) -> Term {
        match value {
            Value::Bv(width, n) => symbols.bits(*width, n),
            Value::Int(i) => Term::Int(int(i)),
            _ => unreachable!(),
        }
    }

    static PACKAGE: LazyLock<Package> = LazyLock::new(|| {
        stemma_core::read_text(include_str!("../../../tests/core/engine.core")).unwrap()
    });

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(5_000))]

        /// A wrong encoding could prove what is not true, and nothing else
        /// would notice.
        #[test]
        fn both_readings_agree(
            (truth, args) in (1u32..70, 1u32..70).prop_flat_map(|(m, n)| {
                let int = any::<i64>().prop_map(|i| Value::Int(i.into()));
                (truths([m, m, n]), (argument(m), argument(m), argument(n), int))
            })
        ) {
            let args = [args.0, args.1, args.2, args.3];
            let store = Store::new(&PACKAGE);
            let expected = Given::new(&args, &store, &store).holds(&truth);
            for whole in [false, true] {
                let symbols = Symbols::new(&PACKAGE, whole);
                let terms: Vec<Term> = args.iter().map(|a| term(a, &symbols)).collect();
                let encoded = Scope::new(&symbols, &terms).truth(&truth).unwrap();
                let found = Model::new().eval(&encoded, true).unwrap().as_bool();
                prop_assert_eq!(found.ok_or_else(String::new), expected.clone(), "{:?} {:?}", truth, args);
            }
        }

    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(300))]

        /// The same for a definition that uses itself.
        #[test]
        fn definitions_that_use_themselves_agree(
            bytes in proptest::collection::vec(prop_oneof![0u8..4, any::<u8>()], 0..6),
        ) {
            let package =
                stemma_core::read_text(include_str!("../../../tests/core/loops.core")).unwrap();
            let text = "
                define step(data: sequence of uint8, at: int) = if data[at] == 0 then 1 else data[at]
                define odd(data: sequence of uint8, at: int) =
                  if at >= size(data) then false else not odd(data, at + step(data, at))
                  decreases size(data) - at
                define total(data: sequence of uint8, at: int, twice: bool) =
                  if at >= size(data) then 0
                  else (if twice and odd(data, at) then 2 * data[at] else data[at])
                    + total(data, at + step(data, at), not twice)
                  decreases size(data) - at
                contract fixed.total(p: const uint8_t*, n: uint64)
                  let data = memory(p, n)
                  returns uint32(total(data, 0, true))";
            let items = stemma_spec::parse(text, Place { line: 1, column: 1 }).unwrap();
            let items: Vec<_> = items.into_iter().map(|item| ((), item)).collect();
            let set = stemma_spec::set::Set::new(&items, &package).unwrap();
            let Outcome::Returns(Expr::Wrap(_, total)) = &set.contracts[0].1.cases[0].outcome
            else { panic!("{set:?}") };

            // The meaning, written once more.
            let steps = |at: usize| at + usize::from(bytes[at].max(1));
            let odd = |mut at: usize| {
                let mut odd = false;
                while at < bytes.len() {
                    (at, odd) = (steps(at), !odd);
                }
                odd
            };
            let (mut at, mut twice, mut sum) = (0, true, 0u64);
            while at < bytes.len() {
                sum += u64::from(bytes[at]) * if twice && odd(at) { 2 } else { 1 };
                (at, twice) = (steps(at), !twice);
            }

            let size = Value::bv(64, bytes.len() as u64);
            let args = [Value::Ptr(Pointer::to_bytes(1, &bytes)), size];
            let store = Store::new(&package);
            prop_assert_eq!(Given::new(&args, &store, &store).count(total), Ok(sum.into()));

            let mut symbols = Symbols::new(&package, true);
            symbols.unfold = 9;
            let pointer = crate::pointer::Pointer::fresh("p", &symbols);
            let region = symbols.regions.borrow()[0].clone();
            let zero = Int::from_i64(0);
            let mut known = vec![pointer.region().ne(&zero), region.start.value.eq(&zero)];
            for (i, b) in bytes.iter().enumerate() {
                let place = Int::from_u64(i as u64);
                known.push(symbols.byte(&region, &place).eq(Int::from_u64((*b).into())));
            }
            let terms = [Term::Ptr(pointer), symbols.bits(64, &bytes.len().into())];
            let scope = Scope::new(&symbols, &terms);
            let equal = Truth::Compare(
                Comparison::Equal, total.clone(), Number::Constant(sum.into()));
            let equal = scope.truth(&equal).unwrap();
            let ask = |last: &Bool| {
                let facts = symbols.facts();
                Query::new(facts.iter().chain(&known).chain([last])).ask(Default::default())
            };
            prop_assert!(matches!(ask(&equal), Answer::Satisfiable(_)));
            prop_assert!(matches!(ask(&equal.not()), Answer::Unsatisfiable));
        }

        /// Sums and bytes are described by facts, so here the solver has to find
        /// the value, and no other one.
        #[test]
        fn sums_and_bytes_agree(
            bytes in proptest::collection::vec(any::<u8>(), 0..6),
            (count, skip, by, constant) in (-1i64..8, 0u64..3, 1i64..5, -3i64..4),
            divide in any::<bool>(),
        ) {
            // sum of (data[k + skip] div by, or if k mod by == 1 then ...) + constant
            let skipped = Number::Add(Number::Bound(0).into(), Number::Constant(skip.into()).into());
            let data = Bytes {
                pointer: Expr::Param(0),
                size: Number::Constant(bytes.len().into()),
                when: Moment::Before,
            };
            let element = Expr::Element(data.into(), skipped.into());
            let byte = Arc::new(Number::Of { signed: false, width: 8, value: element.into() });
            let rest = Number::Remainder(Number::Bound(0).into(), by.into());
            let odd = Truth::Compare(Comparison::Equal, rest, Number::Constant(1.into()));
            let part = match divide {
                true => Number::Divide(byte, by.into()),
                false => Number::If(odd.into(), byte, Number::Constant(7.into()).into()),
            };
            let value = Number::Add(part.into(), Number::Constant(constant.into()).into());
            let count = Number::Constant(count.into());
            let sum = Number::Sum { name: 0, count: count.into(), value: value.into() };

            let args = [Value::Ptr(Pointer::to_bytes(1, &bytes))];
            let store = Store::new(&PACKAGE);
            let expected = Given::new(&args, &store, &store).count(&sum).unwrap();
            let mut symbols = Symbols::new(&PACKAGE, true);
            symbols.unfold = 9;
            let pointer = crate::pointer::Pointer::fresh("p", &symbols);
            let region = symbols.regions.borrow()[0].clone();
            let zero = Int::from_i64(0);
            let mut known = vec![pointer.region().ne(&zero), region.start.value.eq(&zero)];
            for (i, b) in bytes.iter().enumerate() {
                let place = Int::from_u64(i as u64);
                known.push(symbols.byte(&region, &place).eq(Int::from_u64((*b).into())));
            }
            let terms = [Term::Ptr(pointer)];
            let scope = Scope::new(&symbols, &terms);
            let equal = Truth::Compare(Comparison::Equal, sum, Number::Constant(expected));
            let equal = scope.truth(&equal).unwrap();
            let ask = |last: &Bool| {
                let facts = symbols.facts();
                Query::new(facts.iter().chain(&known).chain([last])).ask(Default::default())
            };
            prop_assert!(matches!(ask(&equal), Answer::Satisfiable(_)));
            prop_assert!(matches!(ask(&equal.not()), Answer::Unsatisfiable));
        }
    }
}
