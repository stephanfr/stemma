//! What a contract means: as solver terms, and as values. The two share no
//! code, like the two readings of Core.

use std::collections::HashMap;

use num_bigint::{BigInt, BigUint, Sign};
use stemma_core::ast::{Package, Type};
use stemma_solver::z3::ast::{BV, Bool, Int};
use stemma_solver::{Answer, Query};
use stemma_spec::Place;
use stemma_spec::checked::{Comparison, Contract, Number, Outcome, Truth, Value as Expr};

use crate::check::Options;
use crate::encode::{self, Term, bv};
use crate::value::{Value, signed};

/// The contracts that hold, by the instance they are about.
pub type Contracts<'a> = HashMap<&'a str, &'a Contract>;

// As solver terms

/// A number as the solver sees it: with a sign and enough bits for every value
/// it can have, since mixing bit-vectors with integers is very slow.
enum Encoded {
    Bits(BV),
    Unbounded(Int),
}

impl Encoded {
    fn unbounded(self) -> Int {
        match self {
            Encoded::Bits(b) => b.to_int(true),
            Encoded::Unbounded(i) => i,
        }
    }
}

fn both(
    a: Encoded,
    b: Encoded,
    width: fn(u32, u32) -> u32,
    bits: impl FnOnce(&BV, &BV) -> BV,
    unbounded: impl FnOnce(&Int, &Int) -> Int,
) -> Encoded {
    match (a, b) {
        (Encoded::Bits(a), Encoded::Bits(b)) => {
            let width = width(a.get_size(), b.get_size());
            Encoded::Bits(bits(&widened(&a, width), &widened(&b, width)))
        }
        (a, b) => Encoded::Unbounded(unbounded(&a.unbounded(), &b.unbounded())),
    }
}

fn widened(a: &BV, width: u32) -> BV {
    if a.get_size() == width { a.clone() } else { a.sign_ext(width - a.get_size()) }
}

fn number(n: &Number, args: &[Term]) -> Encoded {
    match n {
        Number::Constant(n) => {
            let width = n.bits() as u32 + 1;
            let size = BigInt::from(1) << width;
            let positive = if n.sign() == Sign::Minus { n + size } else { n.clone() };
            Encoded::Bits(bv(width, &positive.to_biguint().expect("not negative")))
        }
        Number::Of { signed, value: v, .. } => match value(v, args) {
            Term::Bv(b) => Encoded::Bits(if *signed { b } else { b.zero_ext(1) }),
            _ => unreachable!("resolved"),
        },
        Number::Unbounded(v) => match value(v, args) {
            Term::Int(i) => Encoded::Unbounded(i),
            _ => unreachable!("resolved"),
        },
        Number::Add(a, b) => {
            let widest = |m: u32, n: u32| m.max(n) + 1;
            both(number(a, args), number(b, args), widest, |a, b| a.bvadd(b), |a, b| a + b)
        }
        Number::Subtract(a, b) => {
            let widest = |m: u32, n: u32| m.max(n) + 1;
            both(number(a, args), number(b, args), widest, |a, b| a.bvsub(b), |a, b| a - b)
        }
        Number::Multiply(a, b) => {
            both(number(a, args), number(b, args), |m, n| m + n, |a, b| a.bvmul(b), |a, b| a * b)
        }
    }
}

pub(crate) fn value(v: &Expr, args: &[Term]) -> Term {
    match v {
        Expr::Param(i) => args[*i].clone(),
        Expr::Field(record, field) => match value(record, args) {
            Term::Rec(_, fields) => {
                fields.into_iter().find(|(f, _)| f == field).expect("resolved").1
            }
            _ => unreachable!("resolved"),
        },
        Expr::Truth(t) => Term::Bool(truth(t, args)),
        Expr::Whole(n) => Term::Int(number(n, args).unbounded()),
        Expr::Wrap(width, n) => Term::Bv(match number(n, args) {
            Encoded::Bits(b) if b.get_size() < *width => widened(&b, *width),
            Encoded::Bits(b) if b.get_size() == *width => b,
            Encoded::Bits(b) => b.extract(width - 1, 0),
            Encoded::Unbounded(i) => BV::from_int(&i, *width),
        }),
    }
}

pub(crate) fn truth(t: &Truth, args: &[Term]) -> Bool {
    match t {
        Truth::Constant(b) => Bool::from_bool(*b),
        Truth::Of(v) => value(v, args).bool(),
        Truth::Not(a) => truth(a, args).not(),
        Truth::And(a, b) => Bool::and(&[truth(a, args), truth(b, args)]),
        Truth::Or(a, b) => Bool::or(&[truth(a, args), truth(b, args)]),
        Truth::Same(a, b) => value(a, args).equals(&value(b, args)),
        Truth::Compare(how, a, b) => {
            use Comparison::*;
            match (number(a, args), number(b, args)) {
                (Encoded::Bits(a), Encoded::Bits(b)) => {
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
                (a, b) => {
                    let (a, b) = (a.unbounded(), b.unbounded());
                    match how {
                        Equal => a.eq(&b),
                        NotEqual => a.eq(&b).not(),
                        Less => a.lt(&b),
                        LessEqual => a.le(&b),
                        Greater => a.gt(&b),
                        GreaterEqual => a.ge(&b),
                    }
                }
            }
        }
    }
}

// As values

fn count(n: &Number, args: &[Value]) -> BigInt {
    match n {
        Number::Constant(n) => n.clone(),
        Number::Of { signed: with_sign, value: v, .. } => match compute(v, args) {
            Value::Bv(width, bits) if *with_sign => signed(width, &bits),
            Value::Bv(_, bits) => bits.into(),
            _ => unreachable!("resolved"),
        },
        Number::Unbounded(v) => match compute(v, args) {
            Value::Int(i) => i,
            _ => unreachable!("resolved"),
        },
        Number::Add(a, b) => count(a, args) + count(b, args),
        Number::Subtract(a, b) => count(a, args) - count(b, args),
        Number::Multiply(a, b) => count(a, args) * count(b, args),
    }
}

pub(crate) fn compute(v: &Expr, args: &[Value]) -> Value {
    match v {
        Expr::Param(i) => args[*i].clone(),
        Expr::Field(record, field) => match compute(record, args) {
            Value::Rec(_, fields) => {
                fields.into_iter().find(|(f, _)| f == field).expect("resolved").1
            }
            _ => unreachable!("resolved"),
        },
        Expr::Truth(t) => Value::Bool(holds(t, args)),
        Expr::Whole(n) => Value::Int(count(n, args)),
        Expr::Wrap(width, n) => {
            let size = BigInt::from(1) << *width;
            let rest = ((count(n, args) % &size) + &size) % size;
            Value::Bv(*width, rest.to_biguint().expect("not negative"))
        }
    }
}

pub(crate) fn holds(t: &Truth, args: &[Value]) -> bool {
    match t {
        Truth::Constant(b) => *b,
        Truth::Of(v) => compute(v, args) == Value::Bool(true),
        Truth::Not(a) => !holds(a, args),
        Truth::And(a, b) => holds(a, args) && holds(b, args),
        Truth::Or(a, b) => holds(a, args) || holds(b, args),
        Truth::Same(a, b) => compute(a, args) == compute(b, args),
        Truth::Compare(how, a, b) => {
            let order = count(a, args).cmp(&count(b, args));
            match how {
                Comparison::Equal => order.is_eq(),
                Comparison::NotEqual => order.is_ne(),
                Comparison::Less => order.is_lt(),
                Comparison::LessEqual => order.is_le(),
                Comparison::Greater => order.is_gt(),
                Comparison::GreaterEqual => order.is_ge(),
            }
        }
    }
}

/// Whether the caller did its part.
pub(crate) fn required(c: &Contract, args: &[Value]) -> bool {
    c.requires.iter().all(|(_, t)| holds(t, args))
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

fn unknowns(package: &Package, c: &Contract) -> Result<Vec<Term>, String> {
    c.params.iter().map(|p| Term::fresh(&p.name, &p.ty, package)).collect()
}

/// Examines a contract without any code.
pub fn examine(package: &Package, c: &Contract, options: &Options) -> Vec<Problem> {
    let args = match unknowns(package, c) {
        Ok(args) => args,
        Err(reason) => {
            return vec![Problem { at: c.at, what: Fault::Undecided(reason), example: None }];
        }
    };
    let requires: Vec<Bool> = c.requires.iter().map(|(_, t)| truth(t, &args)).collect();
    let cases: Vec<Bool> = c.cases.iter().map(|case| truth(&case.when, &args)).collect();
    // `Some` with inputs if they can all be true at once.
    let possible = |conditions: &[&Bool]| -> Result<Option<Vec<Value>>, String> {
        let query = Query::new(requires.iter().chain(conditions.iter().copied()));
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
        match answer {
            Answer::Unsatisfiable => Ok(None),
            Answer::Unknown(reason) => Err(reason),
            Answer::Satisfiable(model) => {
                let values = args.iter().map(|a| a.value(&model)).collect::<Option<Vec<_>>>();
                values.map(Some).ok_or_else(|| "the solver's answer could not be read".into())
            }
        }
    };

    let mut problems = vec![];
    let mut add = |at, what, example| problems.push(Problem { at, what, example });
    match possible(&[]) {
        Ok(Some(_)) => {}
        Ok(None) => {
            // Everything below would be true of no input at all.
            add(c.requires.first().map_or(c.at, |r| r.0), Fault::Impossible, None);
            return problems;
        }
        Err(reason) => add(c.at, Fault::Undecided(reason), None),
    }
    // Examples are confirmed by the other reading of the contract.
    let confirmed = |values: &[Value], test: &dyn Fn(&[bool]) -> bool| {
        let applies: Vec<bool> = c.cases.iter().map(|case| holds(&case.when, values)).collect();
        required(c, values) && test(&applies)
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
    c.params.iter().for_each(|p| find_leaves(package, &p.ty, &mut leaves));
    let constants = constants(c);
    let pools: Vec<Vec<Value>> = leaves.iter().map(|ty| simple_values(ty, &constants)).collect();
    let total = pools.iter().try_fold(1usize, |n, p| n.checked_mul(p.len())).unwrap_or(usize::MAX);
    let mut found: Vec<Vec<Sample>> = vec![vec![]; c.cases.len()];
    let sample = |case: usize, inputs: Vec<Value>| {
        let result = match &c.cases[case].outcome {
            Outcome::Returns(v) => Some(Ok(compute(v, &inputs))),
            Outcome::Raises(kind) => Some(Err(kind.clone())),
            Outcome::Unspecified => None,
        };
        Sample { case, inputs, result }
    };
    if pools.iter().all(|p| !p.is_empty()) {
        for n in 0..total.min(TRIES) {
            let mut rest = n;
            let mut chosen = pools.iter().map(|pool| {
                let value = pool[rest % pool.len()].clone();
                rest /= pool.len();
                value
            });
            let inputs = c.params.iter().map(|p| assemble(package, &p.ty, &mut chosen));
            let inputs: Vec<Value> = inputs.collect();
            let case = c.cases.iter().position(|case| holds(&case.when, &inputs));
            if let Some(case) = case.filter(|i| found[*i].len() < EACH && required(c, &inputs)) {
                found[case].push(sample(case, inputs));
            }
        }
    }
    let missing: Vec<usize> = (0..c.cases.len()).filter(|i| found[*i].is_empty()).collect();
    if let Ok(args) = unknowns(package, c) {
        for case in missing {
            let requires = c.requires.iter().map(|(_, t)| truth(t, &args));
            let all: Vec<Bool> = requires.chain([truth(&c.cases[case].when, &args)]).collect();
            if let Answer::Satisfiable(model) = Query::new(&all).ask(options.limits)
                && let Some(values) = args.iter().map(|a| a.value(&model)).collect()
            {
                found[case].push(sample(case, values));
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

fn constants(c: &Contract) -> Vec<BigInt> {
    fn numbers(n: &Number, into: &mut Vec<BigInt>) {
        match n {
            Number::Constant(n) => into.push(n.clone()),
            Number::Of { value: v, .. } | Number::Unbounded(v) => values(v, into),
            Number::Add(a, b) | Number::Subtract(a, b) | Number::Multiply(a, b) => {
                numbers(a, into);
                numbers(b, into);
            }
        }
    }
    fn values(v: &Expr, into: &mut Vec<BigInt>) {
        match v {
            Expr::Param(_) => {}
            Expr::Field(v, _) => values(v, into),
            Expr::Truth(t) => truths(t, into),
            Expr::Wrap(_, n) | Expr::Whole(n) => numbers(n, into),
        }
    }
    fn truths(t: &Truth, into: &mut Vec<BigInt>) {
        match t {
            Truth::Constant(_) => {}
            Truth::Of(v) => values(v, into),
            Truth::Not(a) => truths(a, into),
            Truth::And(a, b) | Truth::Or(a, b) => {
                truths(a, into);
                truths(b, into);
            }
            Truth::Same(a, b) => {
                values(a, into);
                values(b, into);
            }
            Truth::Compare(_, a, b) => {
                numbers(a, into);
                numbers(b, into);
            }
        }
    }
    let mut found = vec![];
    c.requires.iter().for_each(|(_, t)| truths(t, &mut found));
    for case in &c.cases {
        truths(&case.when, &mut found);
        if let Outcome::Returns(v) = &case.outcome {
            values(v, &mut found);
        }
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
    use proptest::prelude::*;
    use stemma_solver::z3::ast::Bool as Z3Bool;
    use stemma_solver::z3::{self};

    use super::*;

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

    fn term(value: &Value) -> Term {
        match value {
            Value::Bv(width, n) => Term::Bv(bv(*width, n)),
            Value::Int(i) => Term::Int(i.to_string().parse().unwrap()),
            _ => unreachable!(),
        }
    }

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
            let terms: Vec<Term> = args.iter().map(term).collect();
            let encoded: Z3Bool = super::truth(&truth, &terms);
            let found = z3::Model::new().eval(&encoded, true).unwrap().as_bool();
            prop_assert_eq!(found, Some(holds(&truth, &args)), "{:?} {:?}", truth, args);
        }
    }
}
