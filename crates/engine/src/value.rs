//! Concrete values: inputs, results and counterexamples.

use std::fmt;
use std::sync::Arc;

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
    Ptr(Pointer),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pointer {
    pub base: Base,
    /// In bytes, from the start of what it points into.
    pub offset: u64,
}

#[derive(Debug, Clone)]
pub enum Base {
    Null,
    /// Memory that was there before the function was called.
    Given(Arc<Block>),
    /// Memory that the running program made, by its number.
    Own(usize),
}

/// Two pointers are the same if they lead to the same place, whatever is there.
impl PartialEq for Base {
    fn eq(&self, other: &Base) -> bool {
        match (self, other) {
            (Base::Null, Base::Null) => true,
            (Base::Given(a), Base::Given(b)) => a.id == b.id,
            (Base::Own(a), Base::Own(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Base {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    /// Tells it from others with equal contents.
    pub id: u64,
    pub address: u64,
    pub live: bool,
    /// Nobody may write to a constant.
    pub constant: bool,
    /// `None` for those that were never written.
    pub bytes: Vec<Option<u8>>,
    /// Those that are in it, by their place. The bytes there do not count.
    pub pointers: Vec<(u64, Pointer)>,
}

impl Pointer {
    pub const NULL: Pointer = Pointer { base: Base::Null, offset: 0 };

    /// To the first of these bytes.
    pub fn to_bytes(id: u64, bytes: &[u8]) -> Pointer {
        Pointer::to(id, bytes, false)
    }

    /// To the first byte of a constant.
    pub fn to_constant(id: u64, bytes: &[u8]) -> Pointer {
        Pointer::to(id, bytes, true)
    }

    fn to(id: u64, bytes: &[u8], constant: bool) -> Pointer {
        let bytes = bytes.iter().map(|b| Some(*b)).collect();
        // Aligned for anything.
        let block = Block { id, address: 4096 * id, live: true, constant, bytes, pointers: vec![] };
        Pointer { base: Base::Given(block.into()), offset: 0 }
    }

    pub fn is_constant(&self) -> bool {
        matches!(&self.base, Base::Given(block) if block.constant)
    }
}

/// As the bytes from there to the end of the memory: `[1, 2, ?]`, where `?` was
/// never written, or `constant [1, 2]`.
impl fmt::Display for Pointer {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let block = match &self.base {
            Base::Null if self.offset == 0 => return write!(f, "null"),
            Base::Null => return write!(f, "null + {}", self.offset),
            Base::Own(n) => return write!(f, "local memory {n} + {}", self.offset),
            Base::Given(block) => block,
        };
        if !block.live {
            return write!(f, "dangling");
        }
        let Some(rest) = usize::try_from(self.offset).ok().and_then(|n| block.bytes.get(n..))
        else {
            let size = block.bytes.len();
            return write!(f, "outside of its memory, at {} of {size}", self.offset);
        };
        let shown = rest.iter().map(|b| b.map_or("?".into(), |b| b.to_string()));
        let what = if block.constant { "constant " } else { "" };
        write!(f, "{what}[{}]", shown.collect::<Vec<_>>().join(", "))
    }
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
            (Value::Ptr(_), Type::Ptr) => true,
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
            Value::Ptr(p) => write!(f, "{p}"),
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
