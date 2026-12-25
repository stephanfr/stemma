//! Fixed-width integers as whole numbers. Solvers are poor at mixing
//! bit-vectors with sums and remainders, but good at whole numbers alone, so
//! functions whose contracts need those are encoded this way throughout.

use num_bigint::{BigInt, BigUint};
use stemma_core::Op;
use stemma_solver::z3::ast::{Bool, Int};

use crate::encode::{Term, any};
use crate::symbols::Symbols;

/// A number from 0 up to, but not including, 2 to the power of `width`.
#[derive(Debug, Clone, PartialEq)]
pub struct Nat {
    pub width: u32,
    pub value: Int,
    /// Set if it is a constant.
    pub known: Option<BigUint>,
    /// It is less than 2 to this power, which is at most `width`.
    bound: u32,
    /// So many of its lowest bits are 0.
    zeros: u32,
    /// It is this number plus a constant, wrapped around.
    from: Option<(Int, BigUint)>,
}

pub fn int(n: &BigInt) -> Int {
    n.to_string().parse().expect("a decimal number")
}

pub fn power(bits: u32) -> Int {
    int(&(BigInt::from(1) << bits))
}

fn zero() -> Int {
    Int::from_i64(0)
}

impl Nat {
    pub fn constant(width: u32, n: &BigUint) -> Nat {
        Nat {
            width,
            value: int(&n.clone().into()),
            bound: n.bits() as u32,
            zeros: n.trailing_zeros().map_or(width, |z| z as u32),
            known: Some(n.clone()),
            from: None,
        }
    }

    /// The caller knows that the value is in range.
    pub fn new(width: u32, value: Int) -> Nat {
        Nat { width, value, known: None, bound: width, zeros: 0, from: None }
    }

    /// A number known to be less than 2 to the power of `bound`.
    pub fn below(width: u32, value: Int, bound: u32) -> Nat {
        Nat { bound: bound.min(width), ..Nat::new(width, value) }
    }

    /// The remainder of any number.
    pub fn wrapped(width: u32, value: &Int) -> Nat {
        Nat::new(width, value.modulo(power(width)))
    }

    pub fn choose(&self, condition: &Bool, other: &Nat) -> Nat {
        Nat {
            width: self.width,
            value: condition.ite(&self.value, &other.value),
            known: None,
            bound: self.bound.max(other.bound),
            zeros: self.zeros.min(other.zeros),
            from: None,
        }
    }

    /// As something unknown, if it is not a constant, and what is added to it.
    fn parts(&self) -> (Option<&Int>, BigUint) {
        match (&self.known, &self.from) {
            (Some(n), _) => (None, n.clone()),
            (None, Some((from, more))) => (Some(from), more.clone()),
            (None, None) => (Some(&self.value), BigUint::ZERO),
        }
    }

    /// How much further `other` is, wrapped around, if that is a constant.
    pub fn distance(&self, other: &Nat) -> Option<BigUint> {
        let ((a, m), (b, n)) = (self.parts(), other.parts());
        let size = BigUint::from(1u8) << self.width;
        (a == b).then(|| (n + &size - m) % size)
    }

    pub fn plus(&self, more: &BigUint) -> Nat {
        let size = BigUint::from(1u8) << self.width;
        let (from, already) = self.parts();
        let more = (already + more) % &size;
        let Some(from) = from else { return Nat::constant(self.width, &more) };
        let from = from.clone();
        if more == BigUint::ZERO {
            return Nat::new(self.width, from);
        }
        // Written the same way for the same distance, however it was reached.
        let sum = &from + int(&more.clone().into());
        let wrapped = &from - int(&(size - &more).into());
        let value = sum.lt(power(self.width)).ite(&sum, &wrapped);
        Nat { from: Some((from, more)), ..Nat::new(self.width, value) }
    }

    pub fn signed(&self) -> Int {
        if self.bound < self.width {
            return self.value.clone();
        }
        self.negative().ite(&(&self.value - power(self.width)), &self.value)
    }

    fn negative(&self) -> Bool {
        if self.bound < self.width {
            return Bool::from_bool(false);
        }
        self.value.ge(power(self.width - 1))
    }

    /// Bits `low` up to, but not including, `high`, moved down to 0.
    fn part(&self, high: u32, low: u32) -> Int {
        if low >= self.bound || low >= high {
            return zero();
        }
        let above = if low == 0 { self.value.clone() } else { &self.value / power(low) };
        if high >= self.bound { above } else { above.modulo(power(high - low)) }
    }

    fn shifted(&self, by: u32) -> Nat {
        if by >= self.width {
            return Nat::constant(self.width, &BigUint::ZERO);
        }
        Nat {
            width: self.width,
            value: self.part(self.width - by, 0) * power(by),
            known: None,
            bound: (self.bound + by).min(self.width),
            zeros: (self.zeros + by).min(self.width),
            from: None,
        }
    }

    /// The bits that are set in a constant.
    fn masked(&self, mask: &BigUint) -> Nat {
        let (mut sum, mut low) = (None, 0);
        let end = (mask.bits() as u32).min(self.bound);
        while low < end {
            if !mask.bit(low.into()) {
                low += 1;
                continue;
            }
            let high = (low..end).find(|b| !mask.bit((*b).into())).unwrap_or(end);
            let piece = self.part(high, low) * power(low);
            sum = Some(match sum {
                None => piece,
                Some(sum) => sum + piece,
            });
            low = high;
        }
        Nat::below(self.width, sum.unwrap_or_else(zero), mask.bits() as u32)
    }
}

/// The value of an operation on fixed-width integers. What cannot be said in
/// whole numbers becomes an arbitrary value, which is sound for proofs.
pub fn apply(op: Op, index: &[u32], args: &[&Nat], symbols: &Symbols) -> Option<Term> {
    if args.iter().all(|a| a.known.is_some())
        && let Some(known) = constants(op, index, args)
    {
        return Some(known);
    }
    Some(match args {
        [a] => one(op, index, a)?,
        [a, b] if op == Op::Concat => {
            let width = a.width + b.width;
            Term::Nat(Nat::below(width, &a.value * power(b.width) + &b.value, a.bound + b.width))
        }
        [a, b] => two(op, a, b, symbols)?,
        _ => return None,
    })
}

/// The simplest operations on constants, which keep addresses constant.
fn constants(op: Op, index: &[u32], args: &[&Nat]) -> Option<Term> {
    let known: Vec<&BigUint> = args.iter().filter_map(|a| a.known.as_ref()).collect();
    let size = |width: u32| BigUint::from(1u8) << width;
    let width = args[0].width;
    let nat = |width: u32, n: BigUint| Some(Term::Nat(Nat::constant(width, &(n % size(width)))));
    match (op, known.as_slice()) {
        (Op::Bvadd, [a, b]) => nat(width, *a + *b),
        (Op::Bvsub, [a, b]) => nat(width, *a + size(width) - *b),
        (Op::Bvmul, [a, b]) => nat(width, *a * *b),
        (Op::Zext | Op::Trunc, [a]) => nat(index[0], (*a).clone()),
        _ => None,
    }
}

fn one(op: Op, index: &[u32], a: &Nat) -> Option<Term> {
    let width = a.width;
    Some(match op {
        Op::Bvneg => {
            let is_zero = a.value.eq(zero());
            Term::Nat(Nat::new(width, is_zero.ite(&zero(), &(power(width) - &a.value))))
        }
        Op::Bvnot => Term::Nat(Nat::new(width, power(width) - 1 - &a.value)),
        Op::Zext => Term::Nat(Nat { width: index[0], from: None, ..a.clone() }),
        Op::Sext => {
            let filled = &a.value + power(index[0]) - power(width);
            let value = a.negative().ite(&filled, &a.value);
            let bound = if a.bound < width { a.bound } else { index[0] };
            Term::Nat(Nat::below(index[0], value, bound))
        }
        Op::Trunc => Term::Nat(Nat::below(index[0], a.part(index[0], 0), a.bound)),
        Op::Extract => {
            let (high, low) = (index[0] + 1, index[1]);
            Term::Nat(Nat::below(high - low, a.part(high, low), a.bound.saturating_sub(low)))
        }
        Op::Uint => Term::Int(a.value.clone()),
        Op::Sint => Term::Int(a.signed()),
        _ => return None,
    })
}

fn two(op: Op, a: &Nat, b: &Nat, symbols: &Symbols) -> Option<Term> {
    use Term::Bool as B;
    let width = a.width;
    let (x, y) = (&a.value, &b.value);
    let nat = |value: Int| Term::Nat(Nat::new(width, value));
    let below = |value: Int, bound: u32| Term::Nat(Nat::below(width, value, bound));
    let arbitrary = || symbols.arbitrary(width);
    let out_of_range = |n: Int| B(any(&[n.lt(-power(width - 1)), n.ge(power(width - 1))]));
    Some(match op {
        Op::Bvadd => {
            let (sum, bound) = (x + y, a.bound.max(b.bound) + 1);
            let constant = match (&a.known, &b.known) {
                (_, Some(more)) => Some(a.plus(more)),
                (Some(more), _) => Some(b.plus(more)),
                _ => None,
            };
            if bound <= width {
                let from = constant.and_then(|c| c.from);
                Term::Nat(Nat { from, ..Nat::below(width, sum, bound) })
            } else if let Some(sum) = constant {
                Term::Nat(sum)
            } else {
                nat(sum.lt(power(width)).ite(&sum, &(&sum - power(width))))
            }
        }
        Op::Bvsub => {
            let difference = x - y;
            nat(x.ge(y).ite(&difference, &(&difference + power(width))))
        }
        Op::Bvmul => {
            let bound = a.bound + b.bound;
            if bound <= width {
                below(x * y, bound)
            } else {
                Term::Nat(Nat::wrapped(width, &(x * y)))
            }
        }
        Op::Udiv | Op::Urem => {
            let (by_zero, value) = match op {
                Op::Udiv => (power(width) - 1, x / y),
                _ => (x.clone(), x.modulo(y)),
            };
            match &b.known {
                Some(n) if n.bits() > 0 => below(value, a.bound),
                _ => nat(y.eq(zero()).ite(&by_zero, &value)),
            }
        }
        Op::Sdiv | Op::Srem => {
            let size = |n: &Nat| n.negative().ite(&(power(width) - &n.value), &n.value);
            let (m, n) = (size(a), size(b));
            // Of either sign, and never by zero where it is used.
            let (value, negative) = match op {
                Op::Sdiv => (&m / &n, a.negative().eq(b.negative()).not()),
                _ => (m.modulo(&n), a.negative()),
            };
            let negated = power(width) - &value;
            let value = Bool::and(&[&negative, &value.gt(zero())]).ite(&negated, &value);
            let by_zero = match op {
                Op::Sdiv => a.negative().ite(&Int::from_i64(1), &(power(width) - 1)),
                _ => x.clone(),
            };
            nat(y.eq(zero()).ite(&by_zero, &value))
        }
        // No bit is set in both.
        Op::Bvor | Op::Bvxor if a.zeros >= b.bound || b.zeros >= a.bound => {
            below(x + y, a.bound.max(b.bound))
        }
        Op::Bvand | Op::Bvor | Op::Bvxor => {
            let (a, mask) = match (&a.known, &b.known) {
                (_, Some(mask)) => (a, mask),
                (Some(mask), _) => (b, mask),
                _ => return Some(arbitrary()),
            };
            let all: Int = int(&mask.clone().into());
            let ones = mask.bits() == u64::from(width) && mask.count_ones() == u64::from(width);
            let common = a.masked(mask);
            match op {
                Op::Bvand => Term::Nat(common),
                Op::Bvor => nat(&a.value + all - common.value),
                _ if ones => nat(all - &a.value),
                _ => nat(&a.value + all - common.value * 2),
            }
        }
        Op::Shl | Op::Lshr | Op::Ashr => {
            let Some(by) = &b.known else { return Some(arbitrary()) };
            let by = u32::try_from(by).unwrap_or(u32::MAX).min(width);
            match op {
                Op::Shl => Term::Nat(a.shifted(by)),
                Op::Lshr => below(a.part(width, by), a.bound.saturating_sub(by)),
                _ if a.bound < width => below(a.part(width, by), a.bound.saturating_sub(by)),
                _ => {
                    // Division by a positive number rounds down.
                    let value = a.signed() / power(by);
                    nat(a.negative().ite(&(&value + power(width)), &value))
                }
            }
        }
        Op::Ult => B(x.lt(y)),
        Op::Ule => B(x.le(y)),
        Op::Slt => B(a.signed().lt(b.signed())),
        Op::Sle => B(a.signed().le(b.signed())),
        Op::UaddOverflows => B((x + y).ge(power(width))),
        Op::UsubOverflows => B(x.lt(y)),
        Op::UmulOverflows => B((x * y).ge(power(width))),
        Op::SaddOverflows => out_of_range(a.signed() + b.signed()),
        Op::SsubOverflows => out_of_range(a.signed() - b.signed()),
        Op::SmulOverflows => out_of_range(a.signed() * b.signed()),
        Op::SdivOverflows => B(Bool::and(&[x.eq(power(width - 1)), y.eq(power(width) - 1)])),
        _ => return None,
    })
}
