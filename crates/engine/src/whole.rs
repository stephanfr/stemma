//! Fixed-width integers as whole numbers. Solvers are poor at mixing
//! bit-vectors with sums and remainders, but good at whole numbers alone, so
//! functions whose contracts need those are encoded this way throughout.

use num_bigint::{BigInt, BigUint};
use stemma_core::Op;
use stemma_solver::z3::DeclKind;
use stemma_solver::z3::ast::{Ast, Bool, Int};

use crate::encode::{Term, all, any};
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
    /// This much can be added without wrapping around: to what it is `from`, or
    /// to the number itself.
    spare: u64,
    /// If it can only be one of a few constants: which, and when. Exactly one of
    /// the conditions holds.
    pub few: Vec<(Bool, BigUint)>,
    /// So many of its lowest bits are those of this number.
    like: Option<(Int, u32)>,
}

/// As many as are kept apart.
pub const FEW: usize = 8;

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
            spare: 0,
            few: vec![],
            like: None,
        }
    }

    /// The caller knows that the value is in range.
    pub fn new(width: u32, value: Int) -> Nat {
        Nat {
            width,
            value,
            known: None,
            bound: width,
            zeros: 0,
            from: None,
            spare: 0,
            few: vec![],
            like: None,
        }
    }

    /// A number known to be less than 2 to the power of `bound`.
    pub fn below(width: u32, value: Int, bound: u32) -> Nat {
        Nat { bound: bound.min(width), ..Nat::new(width, value) }
    }

    /// The caller knows that this much more is still in range.
    pub fn with_spare(self, spare: u64) -> Nat {
        Nat { spare, ..self }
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
            spare: 0,
            few: self.or_one_of(condition, other),
            like: None,
        }
    }

    /// The constants that it can be. None if there are too many to tell.
    fn each(&self) -> Vec<(Bool, BigUint)> {
        match &self.known {
            Some(n) => vec![(Bool::from_bool(true), n.clone())],
            None => self.few.clone(),
        }
    }

    fn or_one_of(&self, condition: &Bool, other: &Nat) -> Vec<(Bool, BigUint)> {
        let (these, those) = (self.each(), other.each());
        if these.is_empty() || those.is_empty() {
            return vec![];
        }
        let not = condition.not();
        few(where_so(condition, &not, these).into_iter().chain(where_so(&not, condition, those)))
    }

    /// What its lowest bits are like once something is added that ends with so
    /// many zeros.
    fn like_after(&self, zeros: u32) -> (Int, u32) {
        let (like, bits) = self.like.clone().unwrap_or((self.value.clone(), self.width));
        (like, bits.min(zeros))
    }

    /// Whether so many of the lowest bits are surely those of the other number.
    pub fn ends_like(&self, other: &Nat, bits: u32) -> bool {
        self.like.as_ref().is_some_and(|(like, n)| *like == other.value && *n >= bits)
    }

    pub fn equals(&self, other: &Nat) -> Bool {
        compared(self, other, |a, b| a == b).unwrap_or_else(|| self.value.eq(&other.value))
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
            return Nat { spare: self.spare, ..Nat::new(self.width, from) };
        }
        // Written the same way for the same distance, however it was reached.
        let sum = &from + int(&more.clone().into());
        let wrapped = &from - int(&(size - &more).into());
        let value = match more <= BigUint::from(self.spare) {
            true => sum,
            false => sum.lt(power(self.width)).ite(&sum, &wrapped),
        };
        let like = self.like_after(more.trailing_zeros().unwrap_or(0) as u32);
        let spare = self.spare;
        Nat { from: Some((from, more)), spare, like: Some(like), ..Nat::new(self.width, value) }
    }

    /// The number of a place so much further, which nothing wraps around.
    pub fn further(&self, by: u64) -> Int {
        let (from, already) = self.parts();
        let more = already + by;
        match from {
            None => int(&more.into()),
            Some(_) if by == 0 => self.value.clone(),
            Some(from) if more <= BigUint::from(self.spare) => from + int(&more.into()),
            Some(_) => &self.value + Int::from_u64(by),
        }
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
            spare: 0,
            few: vec![],
            like: None,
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

/// Which of these constants are left where something holds. A condition is often
/// about the number itself, such as that it is large. Then it is one of the cases
/// or some of them, and all others are ruled out.
fn where_so(holds: &Bool, fails: &Bool, all: Vec<(Bool, BigUint)>) -> Vec<(Bool, BigUint)> {
    let under_not = |b: &Bool| match b.is_app() && b.decl().kind() == DeclKind::Not {
        true => b.children()[0].as_bool(),
        false => None,
    };
    let mut holds = holds.clone();
    while let Some(again) = under_not(&holds).and_then(|b| under_not(&b)) {
        holds = again;
    }
    let is_one = |case: &Bool| all.iter().any(|(when, _)| when == case);
    let cases = |b: &Bool| -> Vec<Bool> {
        match !is_one(b) && b.is_app() && b.decl().kind() == DeclKind::Or {
            true => b.children().iter().filter_map(|c| c.as_bool()).collect(),
            false => vec![b.clone()],
        }
    };
    let (yes, no) = (cases(&holds), under_not(&holds).unwrap_or_else(|| fails.clone()));
    let no = cases(&no);
    if yes.iter().all(is_one) {
        return all.into_iter().filter(|(when, _)| yes.contains(when)).collect();
    }
    if no.iter().all(is_one) {
        return all.into_iter().filter(|(when, _)| !no.contains(when)).collect();
    }
    all.into_iter().map(|(when, n)| (Bool::and(&[&holds, &when]), n)).collect()
}

/// The same constants, each only once. None if there are too many.
fn few(all: impl Iterator<Item = (Bool, BigUint)>) -> Vec<(Bool, BigUint)> {
    let mut found: Vec<(Bool, BigUint)> = vec![];
    for (when, n) in all {
        match found.iter().position(|(_, m)| *m == n) {
            Some(i) => found[i].0 = Bool::or(&[&found[i].0, &when]),
            None if found.len() == FEW => return vec![],
            None => found.push((when, n)),
        }
    }
    found
}

/// Every combination of the constants that some numbers can be. None if there
/// are too many to tell.
fn combinations(args: &[&Nat]) -> Vec<(Bool, Vec<Nat>)> {
    let each: Vec<_> = args.iter().map(|a| a.each()).collect();
    let count = each.iter().map(Vec::len).product::<usize>();
    if count > FEW * FEW {
        return vec![];
    }
    let combination = |mut n: usize| {
        let mut when = vec![];
        let mut constant = vec![];
        for (arg, each) in args.iter().zip(&each) {
            let (condition, value) = &each[n % each.len()];
            n /= each.len();
            if condition.as_bool() != Some(true) {
                when.push(condition.clone());
            }
            constant.push(Nat::constant(arg.width, value));
        }
        (all(&when), constant)
    };
    (0..count).map(combination).collect()
}

/// What an operation can result in, if each argument is one of a few constants.
fn combined(op: Op, index: &[u32], args: &[&Nat]) -> Vec<(Bool, BigUint)> {
    let results = combinations(args).into_iter().map(|(when, constant)| {
        let constant: Vec<&Nat> = constant.iter().collect();
        match constants(op, index, &constant) {
            Some(Term::Nat(Nat { known: Some(result), .. })) => Some((when, result)),
            _ => None,
        }
    });
    results.collect::<Option<Vec<_>>>().map_or(vec![], |all| few(all.into_iter()))
}

/// Whether two numbers compare like this, if both are among a few constants.
fn compared(a: &Nat, b: &Nat, holds: impl Fn(&BigUint, &BigUint) -> bool) -> Option<Bool> {
    let all = combinations(&[a, b]);
    let holds = |(_, n): &(Bool, Vec<Nat>)| match (&n[0].known, &n[1].known) {
        (Some(a), Some(b)) => holds(a, b),
        _ => unreachable!("constants"),
    };
    let count = all.iter().filter(|n| holds(n)).count();
    match count {
        _ if all.is_empty() => None,
        0 => Some(Bool::from_bool(false)),
        n if n == all.len() => Some(Bool::from_bool(true)),
        _ => Some(any(&all.iter().filter(|n| holds(n)).map(|n| n.0.clone()).collect::<Vec<_>>())),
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
    let few = combined(op, index, args);
    Some(match calculated(op, index, args, symbols)? {
        Term::Nat(n) => {
            let (zeros, like) = match (op, args) {
                (Op::Bvadd, [a, b]) => {
                    let (one, other) = (a.like_after(b.zeros), b.like_after(a.zeros));
                    let like = if one.1 >= other.1 { one } else { other };
                    (a.zeros.min(b.zeros), Some(like))
                }
                (Op::Bvmul, [a, b]) => ((a.zeros + b.zeros).min(n.width), None),
                _ => (n.zeros, n.like.clone()),
            };
            Term::Nat(Nat { few, zeros, like, ..n })
        }
        other => other,
    })
}

fn calculated(op: Op, index: &[u32], args: &[&Nat], symbols: &Symbols) -> Option<Term> {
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
        (Op::Udiv, [a, b]) if b.bits() > 0 => nat(width, *a / *b),
        (Op::Urem, [a, b]) if b.bits() > 0 => nat(width, *a % *b),
        (Op::Shl, [a, b]) => match u32::try_from(*b) {
            Ok(by) if by < width => nat(width, *a << by),
            _ => None,
        },
        (Op::Lshr, [a, b]) => match u32::try_from(*b) {
            Ok(by) if by < width => nat(width, *a >> by),
            _ => None,
        },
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
        Op::Zext => Term::Nat(Nat { width: index[0], from: None, spare: 0, ..a.clone() }),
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

/// What a remainder is after a few subtractions. Solvers are bad at finding this
/// out for a divisor that is not a constant.
fn near(x: &Int, y: &Int, rest: &Int, symbols: &Symbols) {
    let positive = y.gt(zero());
    symbols.learn(positive.implies(Bool::and(&[rest.ge(zero()), rest.lt(y)])));
    for times in 0..3 {
        let (low, high) = (y * Int::from_i64(times), y * Int::from_i64(times + 1));
        let here = Bool::and(&[&positive, &x.ge(&low), &x.lt(high)]);
        symbols.learn(here.implies(rest.eq(x - low)));
    }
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
                let (from, spare) = constant.map_or((None, 0), |c| match c.from {
                    Some(from) => (Some(from), c.spare),
                    None => (None, 0),
                });
                Term::Nat(Nat { from, spare, ..Nat::below(width, sum, bound) })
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
                _ => {
                    let value = match op {
                        Op::Urem => {
                            let rest = symbols.define("rest", value);
                            near(x, y, &rest, symbols);
                            rest
                        }
                        _ => value,
                    };
                    nat(y.eq(zero()).ite(&by_zero, &value))
                }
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
            let sum = Nat::below(width, x + y, a.bound.max(b.bound));
            Term::Nat(Nat { zeros: a.zeros.min(b.zeros), ..sum })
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
        Op::Ult => B(compared(a, b, |a, b| a < b).unwrap_or_else(|| x.lt(y))),
        Op::Ule => B(compared(a, b, |a, b| a <= b).unwrap_or_else(|| x.le(y))),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conditions_rule_out_constants() {
        let [a, b, c, other] = ["a", "b", "c", "other"].map(Bool::new_const);
        let all = || (1u32..).zip([&a, &b, &c]).map(|(n, w)| (w.clone(), n.into())).collect();
        let left = |holds: &Bool| {
            let found = where_so(holds, &holds.not(), all());
            found.iter().map(|(_, n)| u32::try_from(n).unwrap()).collect::<Vec<_>>()
        };
        assert_eq!(left(&b), [2]);
        assert_eq!(left(&b.not()), [1, 3]);
        assert_eq!(left(&b.not().not()), [2]);
        assert_eq!(left(&Bool::or(&[&a, &c])), [1, 3]);
        assert_eq!(left(&Bool::or(&[&a, &c]).not()), [2]);
        // What says nothing about the number rules nothing out.
        assert_eq!(left(&other), [1, 2, 3]);
        assert_eq!(left(&Bool::or(&[&a, &other])), [1, 2, 3]);
    }
}
