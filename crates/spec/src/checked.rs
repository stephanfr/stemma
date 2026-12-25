//! Contracts whose names and types are resolved against a package. Definitions
//! and `let` are filled in, so nothing refers to anything else.

use std::sync::Arc;

use num_bigint::BigInt;
use stemma_core::ast::Type;

use crate::Place;
pub use crate::syntax::Comparison;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    /// The program it is about.
    pub instance: String,
    /// The function's name as written.
    pub function: String,
    pub at: Place,
    pub params: Vec<Param>,
    pub returns: Type,
    pub requires: Vec<(Place, Truth)>,
    pub cases: Vec<Case>,
    pub assumed: Option<String>,
}

impl Contract {
    /// The same contract as if it stood somewhere else.
    pub fn without_places(&self) -> Contract {
        let nowhere = Place { line: 0, column: 0 };
        let mut c = self.clone();
        c.at = nowhere;
        c.requires.iter_mut().for_each(|r| r.0 = nowhere);
        c.cases.iter_mut().for_each(|case| case.at = nowhere);
        c
    }
}

/// What stays true each time a loop starts over.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loop {
    /// The program it is in, and its ID there.
    pub instance: String,
    pub id: String,
    /// As written.
    pub function: String,
    pub number: u32,
    pub at: Place,
    pub keeps: Vec<(Place, Truth)>,
}

impl Loop {
    /// The same claims as if they stood somewhere else.
    pub fn without_places(&self) -> Loop {
        let nowhere = Place { line: 0, column: 0 };
        let mut l = self.clone();
        l.at = nowhere;
        l.keeps.iter_mut().for_each(|k| k.0 = nowhere);
        l
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    /// As the contract calls it.
    pub name: String,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Case {
    pub at: Place,
    /// When it applies. For `otherwise`, when no other case does.
    pub when: Truth,
    pub outcome: Outcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Returns(Value),
    /// Any result that meets the condition, where it is `Value::Result`.
    Such(Truth),
    Raises(String),
    Unspecified,
}

/// A value that Core has too.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    /// As the function was given it.
    Param(usize),
    /// In the condition for a result.
    Result,
    /// In a loop: a variable of the program, as it is now.
    Local(String),
    /// In a loop: the object of this type that a pointer variable points to.
    Held(String, String),
    /// A value of a sequence. Outside of it, 0.
    Element(Arc<Sequence>, Arc<Number>),
    Field(Arc<Value>, String),
    Truth(Truth),
    /// The lowest bits of a number, as many as given.
    Wrap(u32, Number),
    /// An unbounded integer.
    Whole(Number),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Truth {
    Constant(bool),
    /// Of a `bool`.
    Of(Arc<Value>),
    Not(Arc<Truth>),
    And(Arc<Truth>, Arc<Truth>),
    Or(Arc<Truth>, Arc<Truth>),
    /// Two values of one type.
    Same(Arc<Value>, Arc<Value>),
    Compare(Comparison, Number, Number),
    /// These bytes exist and have been written. Only as something required.
    Readable(Arc<Value>, Arc<Number>),
}

/// Bytes in memory, read as numbers without a sign.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sequence {
    pub pointer: Value,
    pub size: Number,
}

/// A mathematical integer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Number {
    Constant(BigInt),
    /// The reading of a fixed-width integer.
    Of {
        signed: bool,
        width: u32,
        value: Arc<Value>,
    },
    /// Of an unbounded integer.
    Unbounded(Arc<Value>),
    Add(Arc<Number>, Arc<Number>),
    Subtract(Arc<Number>, Arc<Number>),
    Multiply(Arc<Number>, Arc<Number>),
    /// Rounds so that the remainder is never negative. The divisor is a
    /// constant and not 0.
    Divide(Arc<Number>, BigInt),
    Remainder(Arc<Number>, BigInt),
    If(Arc<Truth>, Arc<Number>, Arc<Number>),
    /// `value` with 0, 1, … up to `count` - 1 in place of `Bound(name)`. Nothing
    /// if `count` is negative.
    Sum {
        name: u32,
        count: Arc<Number>,
        value: Arc<Number>,
    },
    Bound(u32),
}
