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
    /// The tasks that may call it, if its objects are in use by several.
    pub by: Vec<String>,
    /// How several tasks use what its parameters refer to.
    pub shared: Vec<Shared>,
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
    /// The innermost object around it that several tasks use.
    pub within: Option<Within>,
}

/// An object that several tasks use, and what a rule has to do with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Within {
    /// The parameter that it is in.
    pub param: usize,
    /// In bytes, from where the parameter points.
    pub offset: u64,
    /// The type's name in the package.
    pub ty: String,
    /// The number of the task that owns what the rule is about. Only its own
    /// functions rely on the rule and keep it. Without one, the rule holds at
    /// every moment.
    pub owner: Option<usize>,
}

/// How several tasks use an object of a type at the same time. The object is
/// `Value::Param(0)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shared {
    /// The type's name in the source.
    pub ty: String,
    pub tasks: Vec<String>,
    pub stream: bool,
    pub positions: Vec<Position>,
    pub ring: Option<Ring>,
    /// Nothing else in the object changes while it is in use.
    pub steps: Vec<Step>,
    /// Fields that only one task uses at all.
    pub owns: Vec<Owned>,
    /// The objects inside of it that several tasks use too.
    pub inner: Vec<Inner>,
}

/// A field that only one task reads and changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Owned {
    pub task: usize,
    pub offset: u64,
    pub size: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Inner {
    pub offset: u64,
    /// The type's name in the package.
    pub ty: String,
    /// For each task of the outer object, which one it is here, if any.
    pub roles: Vec<Option<usize>>,
}

/// A count that never wraps around and only moves forward.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Position {
    pub name: String,
    /// What the code keeps: the rest after dividing the count by `every`.
    pub rest: Number,
    pub every: Number,
}

/// Byte `i` of the stream, from `from` up to but not including `to`, is at `i`
/// modulo the size of the memory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ring {
    pub memory: Bytes,
    pub from: Number,
    pub to: Number,
}

/// A field that a task may change while others use the object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    /// Its number in `tasks`.
    pub task: usize,
    /// Where the field is in the object, in bytes.
    pub offset: u64,
    pub ty: Type,
    /// What each change keeps to. `Moment::Before` is before the change.
    pub only: Option<Truth>,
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
        let shared = self.shared.iter().map(|s| s.ty.as_str());
        self.given.iter().chain(&self.kept).map(|r| r.ty.as_str()).chain(shared).collect()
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
    /// These bytes exist and can be written to. Nothing need be there yet.
    Writable(Arc<Bytes>),
    /// They have no byte in common.
    Apart(Arc<Bytes>, Arc<Bytes>),
    /// These bytes exist, have been written, and are a part of a stream.
    Holds(Arc<Holds>),
    /// What the function did about a wake-up.
    Waits(Arc<Waits>),
    /// A definition that uses itself.
    Applied(Arc<Applied>),
    /// The one that this is in, about the same sequences.
    Again(Arc<Vec<Argument>>),
}

/// Bytes in memory that are those of a stream, `from` up to but not including
/// `to`. There are as many of them, unless the memory is a ring.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Holds {
    pub bytes: Bytes,
    pub of: Object,
    pub from: Number,
    pub to: Number,
    /// Byte `i` of the stream is at `i` modulo the size of the memory.
    pub ring: bool,
}

/// What a function did, at moments that nobody else can see. It is only ever
/// claimed, never denied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Waits {
    /// An integer in memory. It is set if it is not 0.
    pub flag: Load,
    /// Both are about the moment that is looked at, `Moment::After`.
    pub condition: Truth,
    /// `false`: it set the flag, and the condition was false after that. `true`:
    /// the flag was not set or the condition was false, and the function has not
    /// made the condition true since.
    pub nobody: bool,
}

/// An object that several tasks use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Object {
    /// The type's name in the package.
    pub ty: String,
    pub pointer: Value,
    /// In bytes, from where the pointer points.
    pub offset: u64,
}

/// A count that belongs to an object, by its number in [`Shared::positions`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Count {
    pub of: Object,
    pub index: usize,
    /// About `Value::Param(0)`, as in [`Shared`].
    pub is: Arc<Position>,
    pub when: Moment,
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
    /// Of an object that several tasks use.
    Position(Arc<Count>),
    /// A definition that uses itself.
    Applied(Arc<Applied>),
    /// The one that this is in, about the same sequences.
    Again(Arc<Vec<Argument>>),
}
