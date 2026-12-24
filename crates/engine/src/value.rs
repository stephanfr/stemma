//! Concrete values: inputs, results and counterexamples.

use std::fmt;

use num_bigint::{BigInt, BigUint};
use stemma_core::ast::Type;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    /// Always less than 2 to the power of the width.
    Bv(u32, BigUint),
    Int(BigInt),
    Rec(String, Vec<(String, Value)>),
}

impl Value {
    pub fn bv(width: u32, value: impl Into<BigUint>) -> Value {
        Value::Bv(width, value.into() % (BigUint::from(1u8) << width))
    }

    pub fn has_type(&self, ty: &Type) -> bool {
        match (self, ty) {
            (Value::Unit, Type::Unit) | (Value::Bool(_), Type::Bool) => true,
            (Value::Int(_), Type::Int) => true,
            (Value::Bv(width, _), Type::Bv(wanted)) => width == wanted,
            (Value::Rec(name, _), Type::Rec(wanted)) => name == wanted,
            _ => false,
        }
    }
}

/// As in the text form of Core. Integers with a sign bit also show the signed
/// reading.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Value::Unit => write!(f, "{{}}"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Int(i) => write!(f, "{i}"),
            Value::Bv(width, value) => {
                write!(f, "{value}")?;
                if *width > 1 && value.bit(u64::from(*width) - 1) {
                    write!(f, " (signed: {})", signed(*width, value))?;
                }
                Ok(())
            }
            Value::Rec(_, fields) => {
                write!(f, "{{")?;
                for (i, (name, value)) in fields.iter().enumerate() {
                    write!(f, "{}{name}: {value}", if i == 0 { " " } else { ", " })?;
                }
                write!(f, " }}")
            }
        }
    }
}

pub fn signed(width: u32, value: &BigUint) -> BigInt {
    let value = BigInt::from(value.clone());
    let half = BigInt::from(1) << (width - 1);
    if value >= half { value - (half << 1) } else { value }
}
