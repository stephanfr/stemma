//! Core values and expressions as Z3 terms. Records and pointers are taken apart,
//! so Z3 sees only booleans, bit-vectors and integers.

use num_bigint::{BigInt, BigUint};
use stemma_core::Op;
use stemma_core::ast::Type;
use stemma_solver::z3::ast::{Ast, BV, Bool, Int};
use stemma_solver::z3::{DeclKind, Model};

use crate::pointer::Pointer;
use crate::symbols::Symbols;
use crate::value::Value;
use crate::whole::{self, Nat};

#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    Unit,
    Bool(Bool),
    /// A fixed-width integer, in one of two encodings. See [`Symbols::whole`].
    Bv(BV),
    Nat(Nat),
    Int(Int),
    Ptr(Pointer),
    Rec(String, Vec<(String, Term)>),
}

/// Why something cannot be encoded.
pub type Encoded<T> = Result<T, String>;

pub fn bv(width: u32, value: &BigUint) -> BV {
    BV::from_str(width, &value.to_string()).expect("a decimal number")
}

/// Whether one of them holds. An `or` of nothing is not valid SMT-LIB.
pub fn any(all: &[Bool]) -> Bool {
    match all {
        [] => Bool::from_bool(false),
        [one] => one.clone(),
        _ => Bool::or(all),
    }
}

pub fn all(all: &[Bool]) -> Bool {
    match all {
        [] => Bool::from_bool(true),
        [one] => one.clone(),
        _ => Bool::and(all),
    }
}

impl Term {
    /// An unknown value of a type.
    pub fn fresh(name: &str, ty: &Type, symbols: &Symbols) -> Encoded<Term> {
        Term::fresh_or_own(name, ty, &[], symbols)
    }

    /// The same, but pointers may also lead to this memory of the program.
    pub fn fresh_or_own(name: &str, ty: &Type, owns: &[usize], symbols: &Symbols) -> Encoded<Term> {
        Ok(match ty {
            Type::Unit => Term::Unit,
            Type::Bool => Term::Bool(Bool::fresh_const(name)),
            Type::Bv(width) if symbols.whole => Term::Nat(symbols.nat(name, *width)),
            Type::Bv(width) => Term::Bv(BV::fresh_const(name, *width)),
            Type::Int => Term::Int(Int::fresh_const(name)),
            Type::Rec(record) => {
                let def =
                    symbols.package.types.iter().find(|t| t.name == *record).expect("validated");
                let fields = def.fields.iter().map(|f| {
                    let name = format!("{name}.{}", f.name);
                    let term = Term::fresh_or_own(&name, &f.ty, owns, symbols)?;
                    Ok((f.name.clone(), term))
                });
                Term::Rec(record.clone(), fields.collect::<Encoded<_>>()?)
            }
            Type::Seq(_) => return Err("a value of a sequence type".into()),
            Type::Ptr if symbols.whole => Term::Ptr(Pointer::fresh_or_own(name, owns, symbols)),
            Type::Ptr | Type::Mem(_) => return Err("a value of a pointer or memory type".into()),
            Type::Ref => return Err("a reference to an object".into()),
        })
    }

    pub fn bool(self) -> Bool {
        match self {
            Term::Bool(b) => b,
            _ => unreachable!("validated"),
        }
    }

    pub fn pointer(&self) -> &Pointer {
        match self {
            Term::Ptr(p) => p,
            _ => unreachable!("validated"),
        }
    }

    pub fn equals(&self, other: &Term) -> Bool {
        match (self, other) {
            (Term::Unit, Term::Unit) => Bool::from_bool(true),
            (Term::Bool(a), Term::Bool(b)) => a.eq(b),
            (Term::Bv(a), Term::Bv(b)) => a.eq(b),
            (Term::Nat(a), Term::Nat(b)) => a.equals(b),
            (Term::Int(a), Term::Int(b)) => a.eq(b),
            (Term::Ptr(a), Term::Ptr(b)) => a.equals(b),
            (Term::Rec(_, a), Term::Rec(_, b)) => {
                let equal: Vec<Bool> =
                    a.iter().zip(b).map(|((_, a), (_, b))| a.equals(b)).collect();
                all(&equal)
            }
            _ => unreachable!("validated"),
        }
    }

    /// `self` where the condition holds, and `other` elsewhere.
    pub fn choose(&self, condition: &Bool, other: &Term) -> Term {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (Term::Bool(a), Term::Bool(b)) => Term::Bool(condition.ite(a, b)),
            (Term::Bv(a), Term::Bv(b)) => Term::Bv(condition.ite(a, b)),
            (Term::Nat(a), Term::Nat(b)) => Term::Nat(a.choose(condition, b)),
            (Term::Int(a), Term::Int(b)) => Term::Int(condition.ite(a, b)),
            (Term::Ptr(a), Term::Ptr(b)) => Term::Ptr(a.choose(condition, b)),
            (Term::Rec(name, a), Term::Rec(_, b)) => {
                let fields =
                    a.iter().zip(b).map(|((f, a), (_, b))| (f.clone(), a.choose(condition, b)));
                Term::Rec(name.clone(), fields.collect())
            }
            _ => unreachable!("validated"),
        }
    }

    /// The value in a model. Anything the model leaves open gets some value.
    pub fn value(&self, model: &Model) -> Option<Value> {
        Some(match self {
            Term::Unit => Value::Unit,
            Term::Bool(b) => Value::Bool(model.eval(b, true)?.as_bool()?),
            Term::Bv(b) => {
                // Read through an integer, since `as_u64` stops at 64 bits.
                Value::bv(b.get_size(), number(&model.eval(&b.to_int(false), true)?)?.to_biguint()?)
            }
            Term::Nat(n) => Value::bv(n.width, number(&model.eval(&n.value, true)?)?.to_biguint()?),
            Term::Int(i) => Value::Int(number(&model.eval(i, true)?)?),
            Term::Ptr(p) => Value::Ptr(p.value(model)?),
            Term::Rec(name, fields) => {
                let fields = fields.iter().map(|(f, t)| Some((f.clone(), t.value(model)?)));
                Value::Rec(name.clone(), fields.collect::<Option<_>>()?)
            }
        })
    }
}

/// Z3 prints negative numbers as `(- 5)`.
fn number(i: &Int) -> Option<BigInt> {
    let text = i.to_string();
    match text.strip_prefix("(- ") {
        Some(rest) => Some(-rest.strip_suffix(')')?.parse::<BigInt>().ok()?),
        None => text.parse().ok(),
    }
}

/// `None` for operations on memory and sequences.
pub fn apply(op: Op, index: &[u32], args: &[Term], symbols: &Symbols) -> Option<Term> {
    use Term::{Bool as B, Bv, Int as I};
    Some(match (op, args) {
        (Op::Eq, [a, b]) => B(a.equals(b)),
        (Op::Ne, [a, b]) => B(a.equals(b).not()),
        (Op::Ite, [B(c), a, b]) => a.choose(c, b),
        (Op::Not, [B(a)]) => B(a.not()),
        (Op::And, [B(a), B(b)]) => B(Bool::and(&[a, b])),
        (Op::Or, [B(a), B(b)]) => B(Bool::or(&[a, b])),
        (Op::Implies, [B(a), B(b)]) => B(a.implies(b)),
        (_, [I(a), I(b)]) => match op {
            Op::Add => I(a + b),
            Op::Sub => I(a - b),
            Op::Mul => I(a * b),
            Op::Div => I(a / b),
            Op::Mod => I(a.modulo(b)),
            Op::Lt => B(a.lt(b)),
            Op::Le => B(a.le(b)),
            Op::Gt => B(a.gt(b)),
            Op::Ge => B(a.ge(b)),
            _ => return None,
        },
        (Op::PtrAdd, [Term::Ptr(p), Term::Nat(by)]) => Term::Ptr(p.add(by, symbols)),
        (Op::Offset, [Term::Ptr(p)]) => Term::Nat(p.offset()),
        (Op::Region, [Term::Ptr(p)]) => I(p.region()),
        (Op::IntToBv, [I(i)]) if symbols.whole => Term::Nat(Nat::wrapped(index[0], i)),
        (_, [Term::Nat(a)]) => whole::apply(op, index, &[a], symbols)?,
        (_, [Term::Nat(a), Term::Nat(b)]) => whole::apply(op, index, &[a, b], symbols)?,
        (Op::IntToBv, [I(i)]) => Bv(BV::from_int(i, index[0])),
        (Op::Concat, [Bv(a), Bv(b)]) => Bv(a.concat(b)),
        (_, [Bv(a), Bv(b)]) => pairs(op, a, b)?,
        (_, [Bv(a)]) => match op {
            Op::Bvneg => Bv(a.bvneg()),
            Op::Bvnot => Bv(a.bvnot()),
            Op::Zext => Bv(a.zero_ext(index[0] - a.get_size())),
            Op::Sext => Bv(a.sign_ext(index[0] - a.get_size())),
            Op::Trunc => Bv(a.extract(index[0] - 1, 0)),
            Op::Extract => Bv(a.extract(index[0], index[1])),
            Op::Uint => I(a.to_int(false)),
            Op::Sint => I(a.to_int(true)),
            _ => return None,
        },
        _ => return None,
    })
}

/// How many bits hold every value of a term, as a signed number. Fewer than its
/// width if it was widened before, as C-like languages do all the time.
fn signed_size(a: &BV) -> u32 {
    let width = a.get_size();
    let inner = |i: usize| a.nth_child(i).and_then(|c| c.as_bv());
    let size = match a.safe_decl().map(|d| d.kind()) {
        Ok(DeclKind::SignExt) => inner(0).map(|x| signed_size(&x)),
        Ok(DeclKind::ZeroExt) => inner(0).map(|x| x.get_size() + 1),
        _ => None,
    };
    size.unwrap_or(width).min(width)
}

/// As a product of two numbers that is exact, with no more bits than it needs:
/// solvers find wide multiplications very hard.
fn smul_overflows(a: &BV, b: &BV) -> Bool {
    let width = a.get_size();
    let (m, n) = (signed_size(a), signed_size(b));
    if m + n <= width {
        return Bool::from_bool(false);
    }
    let needed = |x: &BV, size: u32, more: u32| x.extract(size - 1, 0).sign_ext(more);
    let exact = needed(a, m, n).bvmul(needed(b, n, m));
    exact.eq(exact.extract(width - 1, 0).sign_ext(m + n - width)).not()
}

/// Overflow is tested by calculating with more bits. Z3 has operations for it,
/// but other solvers would not understand them.
fn pairs(op: Op, a: &BV, b: &BV) -> Option<Term> {
    use Term::{Bool as B, Bv};
    let width = a.get_size();
    let overflows = |by: u32, signed: bool, calculate: fn(&BV, &BV) -> BV| {
        let wider = |x: &BV| if signed { x.sign_ext(by) } else { x.zero_ext(by) };
        let exact = calculate(&wider(a), &wider(b));
        B(exact.eq(wider(&exact.extract(width - 1, 0))).not())
    };
    Some(match op {
        Op::Bvadd => Bv(a.bvadd(b)),
        Op::Bvsub => Bv(a.bvsub(b)),
        Op::Bvmul => Bv(a.bvmul(b)),
        Op::Udiv => Bv(a.bvudiv(b)),
        Op::Urem => Bv(a.bvurem(b)),
        Op::Sdiv => Bv(a.bvsdiv(b)),
        Op::Srem => Bv(a.bvsrem(b)),
        Op::Bvand => Bv(a.bvand(b)),
        Op::Bvor => Bv(a.bvor(b)),
        Op::Bvxor => Bv(a.bvxor(b)),
        Op::Shl => Bv(a.bvshl(b)),
        Op::Lshr => Bv(a.bvlshr(b)),
        Op::Ashr => Bv(a.bvashr(b)),
        Op::Ult => B(a.bvult(b)),
        Op::Ule => B(a.bvule(b)),
        Op::Slt => B(a.bvslt(b)),
        Op::Sle => B(a.bvsle(b)),
        Op::UaddOverflows => overflows(1, false, |a, b| a.bvadd(b)),
        Op::SaddOverflows => overflows(1, true, |a, b| a.bvadd(b)),
        Op::UsubOverflows => B(a.bvult(b)),
        Op::SsubOverflows => overflows(1, true, |a, b| a.bvsub(b)),
        Op::UmulOverflows => overflows(width, false, |a, b| a.bvmul(b)),
        Op::SmulOverflows => B(smul_overflows(a, b)),
        Op::SdivOverflows => {
            let smallest = bv(width, &(BigUint::from(1u8) << (width - 1)));
            let minus_one = bv(width, &((BigUint::from(1u8) << width) - 1u8));
            B(Bool::and(&[a.eq(&smallest), b.eq(&minus_one)]))
        }
        _ => return None,
    })
}
