//! Pointers as solver terms: where each may point, and when.

use std::rc::Rc;

use num_bigint::BigUint;
use stemma_solver::z3::Model;
use stemma_solver::z3::ast::{Bool, Int};

use crate::encode::Term;
use crate::encode::{Encoded, any};
use crate::symbols::{Region, Symbols};
use crate::value;
use crate::whole::{self, Nat, power};

/// Exactly one of the conditions holds, and no base comes twice.
#[derive(Debug, Clone, PartialEq)]
pub struct Pointer {
    pub ways: Vec<Way>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Way {
    pub when: Bool,
    pub base: Base,
    pub offset: Nat,
}

#[derive(Debug, Clone)]
pub enum Base {
    Null,
    Given(Rc<Region>),
    /// Made by the program itself, by its number.
    Own(usize),
}

impl PartialEq for Base {
    fn eq(&self, other: &Base) -> bool {
        match (self, other) {
            (Base::Null, Base::Null) => true,
            (Base::Given(a), Base::Given(b)) => Rc::ptr_eq(a, b),
            (Base::Own(a), Base::Own(b)) => a == b,
            _ => false,
        }
    }
}

fn and(a: &Bool, b: &Bool) -> Bool {
    match (a.as_bool(), b.as_bool()) {
        (Some(true), _) => b.clone(),
        (_, Some(true)) => a.clone(),
        _ => Bool::and(&[a, b]),
    }
}

impl Pointer {
    pub fn to(base: Base) -> Pointer {
        let offset = Nat::constant(64, &0u8.into());
        Pointer { ways: vec![Way { when: Bool::from_bool(true), base, offset }] }
    }

    /// Null, or anywhere in some memory or outside of it.
    pub fn fresh(name: &str, symbols: &Symbols) -> Pointer {
        let null = Bool::fresh_const(name);
        let region = symbols.region(name);
        let offset = region.start.clone();
        let there = Way { when: null.not(), base: Base::Given(region), offset };
        let mut pointer = Pointer::to(Base::Null);
        pointer.ways[0].when = null;
        pointer.ways.push(there);
        pointer
    }

    /// The same, or into memory that the program made.
    pub fn fresh_or_own(name: &str, owns: &[usize], symbols: &Symbols) -> Pointer {
        let mut pointer = Pointer::fresh(name, symbols);
        for n in owns {
            let here = Bool::fresh_const(name);
            for way in &mut pointer.ways {
                way.when = Bool::and(&[&here.not(), &way.when]);
            }
            let offset = symbols.nat(name, 64);
            pointer.ways.push(Way { when: here, base: Base::Own(*n), offset });
        }
        pointer
    }

    /// Anywhere in one of these, or outside of it.
    pub fn into_one_of(name: &str, bases: &[Base], symbols: &Symbols) -> Pointer {
        let mut others = Bool::from_bool(true);
        let mut ways = vec![];
        for (n, base) in bases.iter().enumerate() {
            let here = Bool::fresh_const(name);
            let last = n + 1 == bases.len();
            let when = if last { others.clone() } else { and(&others, &here) };
            others = and(&others, &here.not());
            ways.push(Way { when, base: base.clone(), offset: symbols.nat(name, 64) });
        }
        Pointer { ways }
    }

    /// Whether it may lead to memory that the program did not make.
    pub fn is_given(&self) -> bool {
        self.ways.iter().any(|way| matches!(way.base, Base::Given(_)))
    }

    pub fn equals(&self, other: &Pointer) -> Bool {
        let mut same = vec![];
        for a in &self.ways {
            for b in &other.ways {
                let one_region = match (&a.base, &b.base) {
                    (Base::Given(a), Base::Given(b)) => a.id.eq(&b.id),
                    (a, b) if a == b => Bool::from_bool(true),
                    _ => continue,
                };
                let offset = a.offset.equals(&b.offset);
                same.push(Bool::and(&[&a.when, &b.when, &one_region, &offset]));
            }
        }
        any(&same)
    }

    pub fn choose(&self, condition: &Bool, other: &Pointer) -> Pointer {
        let otherwise = condition.not();
        let mut ways: Vec<Way> = vec![];
        let sides = [(condition, self), (&otherwise, other)];
        for (side, pointer) in sides {
            for way in &pointer.ways {
                let when = and(side, &way.when);
                match ways.iter_mut().find(|w| w.base == way.base) {
                    Some(there) => {
                        if there.offset != way.offset {
                            there.offset = there.offset.choose(&there.when, &way.offset);
                        }
                        there.when = Bool::or(&[&there.when, &when]);
                    }
                    None => ways.push(Way { when, ..way.clone() }),
                }
            }
        }
        if let [only] = &mut ways[..] {
            only.when = Bool::from_bool(true);
        }
        Pointer { ways }
    }

    pub fn add(&self, by: &Nat, symbols: &Symbols) -> Pointer {
        let mut moved = self.clone();
        for way in &mut moved.ways {
            let sum = whole::apply(stemma_core::Op::Bvadd, &[], &[&way.offset, by], symbols);
            let Some(Term::Nat(sum)) = sum else { unreachable!("an addition") };
            way.offset = sum;
        }
        moved
    }

    /// With a way for each place in the program's own memory, if there are only
    /// a few: such places have to be constant.
    pub fn spread(&self) -> Pointer {
        let mut ways = vec![];
        for (n, way) in self.ways.iter().enumerate() {
            let (offset, left) = (&way.offset, self.ways.len() - n - 1);
            let room = ways.len() + offset.few.len() + left <= whole::FEW;
            let own = matches!(way.base, Base::Own(_)) && offset.known.is_none();
            if !own || offset.few.is_empty() || !room {
                ways.push(way.clone());
                continue;
            }
            ways.extend(offset.few.iter().map(|(when, n)| Way {
                when: and(&way.when, when),
                base: way.base.clone(),
                offset: Nat::constant(offset.width, n),
            }));
        }
        Pointer { ways }
    }

    /// One number for all ways, given one for each.
    pub fn number(&self, one: impl Fn(&Way) -> Encoded<Int>) -> Encoded<Int> {
        let (last, others) = self.ways.split_last().expect("at least one");
        others.iter().try_fold(one(last)?, |rest, way| Ok(way.when.ite(&one(way)?, &rest)))
    }

    /// Whether something holds, given when it does for each way.
    pub fn truth(&self, one: impl Fn(&Way) -> Encoded<Bool>) -> Encoded<Bool> {
        if let [only] = &self.ways[..] {
            return one(only);
        }
        let each = self.ways.iter().map(|way| Ok(and(&way.when, &one(way)?)));
        Ok(any(&each.collect::<Encoded<Vec<_>>>()?))
    }

    pub fn offset(&self) -> Nat {
        let (last, others) = self.ways.split_last().expect("at least one");
        others.iter().fold(last.offset.clone(), |rest, way| way.offset.choose(&way.when, &rest))
    }

    /// A number that tells regions apart: 0 for null, and negative for those
    /// that the program made.
    pub fn region(&self) -> Int {
        let one = |way: &Way| {
            Ok(match &way.base {
                Base::Null => Int::from_i64(0),
                Base::Given(region) => region.id.clone(),
                Base::Own(n) => Int::from_i64(-1 - *n as i64),
            })
        };
        self.number(one).expect("always there")
    }

    pub fn value(&self, model: &Model) -> Option<value::Pointer> {
        let holds = |way: &&Way| model.eval(&way.when, true).and_then(|b| b.as_bool());
        let way = self.ways.iter().find(|way| holds(way) == Some(true))?;
        let base = match &way.base {
            Base::Null => value::Base::Null,
            Base::Given(region) => value::Base::Given(region.read(model, 1 << 17)?.into()),
            Base::Own(n) => value::Base::Own(*n),
        };
        Some(value::Pointer { base, offset: model.eval(&way.offset.value, true)?.as_u64()? })
    }
}

/// Whether `count` bytes from a place are inside something of this size.
pub fn within(offset: &Nat, count: &Int, size: &Int) -> Bool {
    (&offset.value + count).le(size)
}

/// Whether this address is a multiple of `by`.
pub fn aligned(region: &Region, offset: &Nat, by: &Int) -> Bool {
    if let (Some(at), Some(n)) = (region.start.distance(offset), by.as_u64())
        && n > 0
        && region.align > 0
        && region.align.is_multiple_of(n)
    {
        return Bool::from_bool(at % n == BigUint::ZERO);
    }
    if let Some(n) = by.as_u64()
        && n.is_power_of_two()
        && region.align.is_multiple_of(n)
        && region.align > 0
        && offset.ends_like(&region.start, n.trailing_zeros())
    {
        return Bool::from_bool(true);
    }
    ((&region.address + &offset.value).modulo(power(64))).modulo(by).eq(Int::from_i64(0))
}
