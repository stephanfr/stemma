//! The query generator and the interpreter must give every operation the same
//! meaning. Values near the edges are tried far more often than chance would.

use std::sync::LazyLock;

use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;
use stemma_core::Op;
use stemma_core::ast::Package;
use stemma_solver::z3::Model;
use stemma_solver::z3::ast::{Bool, Int};

use crate::encode::{self, Term, bv};
use crate::interpret;
use crate::symbols::Symbols;
use crate::value::Value;
use crate::whole::{Nat, int};

static PACKAGE: LazyLock<Package> = LazyLock::new(|| {
    stemma_core::read_text(include_str!("../../../tests/core/engine.core")).unwrap()
});

/// How a fixed-width integer is given to the encoding.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Form {
    Bits,
    /// As a whole number that is known.
    Known,
    /// As one that only the solver knows.
    Unknown,
}

fn term(value: &Value, form: Form) -> Term {
    match value {
        Value::Bool(b) => Term::Bool(Bool::from_bool(*b)),
        Value::Bv(width, value) => match form {
            Form::Bits => Term::Bv(bv(*width, value)),
            Form::Known => Term::Nat(Nat::constant(*width, value)),
            Form::Unknown => Term::Nat(Nat::new(*width, int(&value.clone().into()))),
        },
        Value::Int(i) => Term::Int(i.to_string().parse::<Int>().unwrap()),
        _ => unreachable!(),
    }
}

fn agree(op: Op, index: &[u32], args: &[Value]) {
    use Form::{Bits, Known, Unknown};
    let expected = interpret::apply(op, index, args);
    if expected.is_none() && matches!(op, Op::Div | Op::Mod) {
        return; // by zero: adapters assert that it does not happen
    }
    // A constant is often only on one side.
    for forms in
        [[Bits, Bits], [Known, Known], [Unknown, Unknown], [Unknown, Known], [Known, Unknown]]
    {
        let symbols = Symbols::new(&PACKAGE, forms[0] != Bits);
        let terms: Vec<Term> =
            args.iter().enumerate().map(|(i, a)| term(a, forms[i.min(1)])).collect();
        let encoded = encode::apply(op, index, &terms, &symbols);
        if symbols.approximate.get() {
            // A shift needs a known amount, and the others one known side.
            let known = match op {
                Op::Shl | Op::Lshr | Op::Ashr => forms[1] == Known,
                Op::Bvand | Op::Bvor | Op::Bvxor => forms.contains(&Known),
                _ => true,
            };
            assert!(!known, "{op:?} is not modeled, given as {forms:?}");
            continue;
        }
        let encoded = encoded.map(|t| t.value(&Model::new()).unwrap());
        assert_eq!(expected, encoded, "{op:?} {index:?} {args:?} {forms:?}");
    }
}

fn bits(width: u32) -> impl Strategy<Value = Value> + Clone {
    let edge = prop_oneof![Just(0i64), Just(1), Just(-1), Just(2), Just(i64::from(width))];
    let half = BigInt::from(1) << (width - 1);
    let near = (edge, any::<bool>()).prop_map(move |(offset, from_half)| {
        let value = if from_half { &half + offset } else { BigInt::from(offset) };
        let size = BigInt::from(1) << width;
        Value::Bv(width, (((value % &size) + &size) % &size).to_biguint().unwrap())
    });
    let random = proptest::collection::vec(any::<u32>(), width.div_ceil(32) as usize);
    prop_oneof![near, random.prop_map(move |digits| Value::bv(width, BigUint::new(digits)))]
}

const PAIRS: &[Op] = &[
    Op::Bvadd,
    Op::Bvsub,
    Op::Bvmul,
    Op::Udiv,
    Op::Urem,
    Op::Sdiv,
    Op::Srem,
    Op::Bvand,
    Op::Bvor,
    Op::Bvxor,
    Op::Shl,
    Op::Lshr,
    Op::Ashr,
    Op::Ult,
    Op::Ule,
    Op::Slt,
    Op::Sle,
    Op::Concat,
    Op::UaddOverflows,
    Op::SaddOverflows,
    Op::UsubOverflows,
    Op::SsubOverflows,
    Op::UmulOverflows,
    Op::SmulOverflows,
    Op::SdivOverflows,
    Op::Eq,
    Op::Ne,
];
const INTEGERS: &[Op] =
    &[Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Mod, Op::Lt, Op::Le, Op::Gt, Op::Ge, Op::Eq, Op::Ne];

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1500))]

    #[test]
    fn on_bit_vectors(
        (a, b) in prop_oneof![Just(1u32), Just(8), Just(32), Just(33), Just(64), Just(128), 1..70u32]
            .prop_flat_map(|width| (bits(width), bits(width))),
        more in 1..70u32,
        (x, y) in (0..1000u32, 0..1000u32),
    ) {
        let Value::Bv(width, _) = a else { unreachable!() };
        for op in PAIRS {
            agree(*op, &[], &[a.clone(), b.clone()]);
        }
        for op in [Op::Bvneg, Op::Bvnot, Op::Uint, Op::Sint] {
            agree(op, &[], std::slice::from_ref(&a));
        }
        agree(Op::Zext, &[width + more], std::slice::from_ref(&a));
        agree(Op::Sext, &[width + more], std::slice::from_ref(&a));
        if width > 1 {
            agree(Op::Trunc, &[1 + x % (width - 1)], std::slice::from_ref(&a));
        }
        let (low, high) = ((x % width).min(y % width), (x % width).max(y % width));
        agree(Op::Extract, &[high, low], std::slice::from_ref(&a));
    }

    /// The query generator treats numbers that were widened before in a special
    /// way.
    #[test]
    fn on_widened_products(
        (a, b) in (1u32..20, 1u32..20).prop_flat_map(|(m, n)| (bits(m), bits(n))),
        (signed_a, signed_b) in any::<(bool, bool)>(),
        more in 0u32..24,
    ) {
        let symbols = Symbols::new(&PACKAGE, false);
        let (Value::Bv(m, _), Value::Bv(n, _)) = (&a, &b) else { unreachable!() };
        let width = m.max(n) + 1 + more;
        let widen = |value: &Value, signed: bool| {
            let op = if signed { Op::Sext } else { Op::Zext };
            let value = std::slice::from_ref(value);
            let encoded = encode::apply(op, &[width], &[term(&value[0], Form::Bits)], &symbols).unwrap();
            (interpret::apply(op, &[width], value).unwrap(), encoded)
        };
        let ((a, x), (b, y)) = (widen(&a, signed_a), widen(&b, signed_b));
        let expected = interpret::apply(Op::SmulOverflows, &[], &[a, b]);
        let encoded = encode::apply(Op::SmulOverflows, &[], &[x, y], &symbols).unwrap();
        prop_assert_eq!(expected, encoded.value(&Model::new()));
    }

    #[test]
    fn on_integers(a in any::<i64>(), b in prop_oneof![-9..9i64, any::<i64>()], width in 1..100u32) {
        for a in [a, a % 50] {
            let (a, b) = (Value::Int(a.into()), Value::Int(b.into()));
            for op in INTEGERS {
                agree(*op, &[], &[a.clone(), b.clone()]);
            }
            agree(Op::IntToBv, &[width], &[a]);
        }
    }
}

#[test]
fn on_booleans() {
    let both = [Value::Bool(false), Value::Bool(true)];
    for a in &both {
        agree(Op::Not, &[], std::slice::from_ref(a));
        for b in &both {
            for op in [Op::And, Op::Or, Op::Implies, Op::Eq, Op::Ne] {
                agree(op, &[], &[a.clone(), b.clone()]);
            }
            agree(Op::Ite, &[], &[a.clone(), b.clone(), Value::Bool(true)]);
        }
    }
}
