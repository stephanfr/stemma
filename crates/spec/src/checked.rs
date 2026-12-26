//! Contracts whose names and types are resolved against a package. Definitions
//! and `let` are filled in, so nothing refers to anything else.

use std::collections::BTreeSet;
use std::sync::Arc;

use num_bigint::BigInt;
use stemma_core::ast::{Refers, Type};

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
    /// What the types of its parameters say about them.
    pub given: Vec<Rule>,
    /// What the types say about its result, and about what it changes.
    pub kept: Vec<Rule>,
    /// Objects that may differ after it, by where they are.
    pub changes: Vec<(Value, Type)>,
    pub cases: Vec<Case>,
    pub assumed: Option<String>,
}

/// Something that holds for every object of a type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    /// The type's name in the source.
    pub ty: String,
    /// The number of the rule in what the type says, counted from 0.
    pub number: usize,
    /// The object, as in `frame.bytes_`.
    pub about: String,
    pub truth: Truth,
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

    /// The types whose rules it uses.
    pub fn types(&self) -> BTreeSet<&str> {
        self.given.iter().chain(&self.kept).map(|r| r.ty.as_str()).collect()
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
    /// Set for a reference to an object. The contract then uses the object.
    pub refers: Option<Refers>,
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
    /// What an object in memory holds.
    Load(Arc<Load>),
    /// So many bytes further on.
    Moved(Arc<Value>, Arc<Number>),
    /// In a loop: a variable of the program, as it is now.
    Local(String),
    /// In a loop: the object of this type that a pointer variable points to.
    Held(String, String),
    /// A value of a sequence. Outside of it, 0.
    Element(Arc<Bytes>, Arc<Number>),
    Field(Arc<Value>, String),
    Truth(Truth),
    /// The lowest bits of a number, as many as given.
    Wrap(u32, Number),
    /// An unbounded integer.
    Whole(Number),
    /// In a definition that uses itself: what it was given.
    Slot(usize),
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
    /// These bytes exist and have been written.
    Readable(Arc<Bytes>),
    /// They have no byte in common.
    Apart(Arc<Bytes>, Arc<Bytes>),
    /// A definition that uses itself.
    Applied(Arc<Applied>),
    /// The one that this is in, about the same sequences.
    Again(Arc<Vec<Argument>>),
}

/// A definition that uses itself. It cannot be filled in, so it stays.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursive {
    pub name: String,
    /// `Value::Slot` counts these. A sequence has two: its pointer and its size.
    pub slots: Vec<Slot>,
    /// Smaller each time that it is used again, and not negative before.
    pub decreases: Number,
    pub body: Body,
    /// Expressions inside expressions in it, with others filled in.
    pub depth: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Slot {
    Number,
    Truth,
    Fixed(u32),
    /// Where a sequence starts.
    Pointer(Moment),
    /// How long the sequence before it is.
    Size,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Body {
    Number(Number),
    Truth(Truth),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Applied {
    pub of: Arc<Recursive>,
    pub args: Vec<Argument>,
}

/// What a slot is given. When a definition uses itself, its sequences stay the
/// same, so they are left out.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Argument {
    Number(Number),
    Truth(Truth),
    /// With a fixed width, or a pointer.
    Value(Value),
}

/// A place in memory, and the type of what is there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Load {
    pub pointer: Value,
    /// In bytes, from where the pointer points.
    pub offset: u64,
    pub ty: Type,
    pub when: Moment,
}

/// Memory changes, so what is in it depends on when one looks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Moment {
    /// When the function is called.
    Before,
    /// When it is done. In a loop, now.
    After,
}

/// Bytes in memory. As a sequence, they are numbers without a sign.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bytes {
    pub pointer: Value,
    pub size: Number,
    pub when: Moment,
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
    /// A definition that uses itself.
    Applied(Arc<Applied>),
    /// The one that this is in, about the same sequences.
    Again(Arc<Vec<Argument>>),
}
