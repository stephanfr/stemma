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
    Raises(String),
    Unspecified,
}

/// A value that Core has too.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Param(usize),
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
}
