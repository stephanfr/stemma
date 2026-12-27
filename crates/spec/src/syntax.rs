//! Definitions and contracts as written.

use num_bigint::BigInt;

use crate::Place;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Define(Define),
    Contract(Contract),
    Loop(Loop),
    Type(Type),
    Requirement(Requirement),
}

impl Item {
    /// For a loop, that of its function. For a requirement, where it is from.
    pub fn name(&self) -> &str {
        match self {
            Item::Define(d) => &d.name,
            Item::Contract(c) => &c.function,
            Item::Loop(l) => &l.function,
            Item::Type(t) => &t.name,
            Item::Requirement(r) => &r.name,
        }
    }

    pub fn at(&self) -> Place {
        match self {
            Item::Define(d) => d.at,
            Item::Contract(c) => c.at,
            Item::Loop(l) => l.at,
            Item::Type(t) => t.at,
            Item::Requirement(r) => r.at,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub at: Place,
    pub name: String,
    /// As written, since its spelling belongs to the source language. Empty for
    /// `this`.
    pub ty: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Define {
    pub at: Place,
    pub name: String,
    pub params: Vec<Param>,
    pub value: Expr,
    /// For one that uses itself: a number that gets smaller each time, and is
    /// never negative when it does.
    pub decreases: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    pub at: Place,
    /// The function's full name in the source language.
    pub function: String,
    pub params: Vec<Param>,
    /// The tasks that may call it, if its objects are in use by several.
    pub by: Vec<Name>,
    pub lets: Vec<Let>,
    pub requires: Vec<Expr>,
    /// The objects that it may change.
    pub changes: Vec<Expr>,
    pub cases: Vec<Case>,
    /// Why the contract is taken on trust, if it is.
    pub assumed: Option<String>,
}

/// What stays true each time a loop starts over.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Loop {
    pub at: Place,
    /// Counted from 1, in the order written.
    pub number: u32,
    pub function: String,
    pub params: Vec<Param>,
    pub lets: Vec<Let>,
    pub keeps: Vec<Expr>,
}

/// What holds for every object of a type. Whoever gives one to a function, or
/// returns one, makes sure of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Type {
    pub at: Place,
    pub name: String,
    /// Those that may use an object at the same time, one task as each.
    pub tasks: Vec<Name>,
    /// All bytes that will ever pass through an object, for proofs only.
    pub stream: Option<Name>,
    pub positions: Vec<Position>,
    pub always: Vec<Expr>,
    pub ring: Option<Ring>,
    /// Once an object is in use, nothing else in it changes.
    pub changes: Vec<Step>,
    /// Fields that only one task uses at all.
    pub owns: Vec<Owns>,
    /// Which tasks its tasks are for the objects inside of it.
    pub plays: Vec<Plays>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub at: Place,
    pub name: String,
}

/// A count that never wraps around and only moves forward.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Position {
    pub at: Place,
    pub name: String,
    /// What the code keeps of it: the rest after dividing it by `every`.
    pub rest: Expr,
    pub every: Expr,
}

/// `ring memory(p, n) holds data[a .. b]`: byte `i` is at `i mod n`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ring {
    pub at: Place,
    pub memory: Expr,
    pub holds: Expr,
}

/// What a task may change while others use the object, and in which way.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub at: Place,
    pub task: String,
    pub fields: Vec<Expr>,
    pub only: Option<Expr>,
}

/// `task owns a, b`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Owns {
    pub at: Place,
    pub task: String,
    pub fields: Vec<Expr>,
}

/// `task is role of field`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plays {
    pub at: Place,
    pub task: String,
    pub role: String,
    pub of: Expr,
}

/// Something that another document asks for, such as a standard.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Requirement {
    pub at: Place,
    /// The document and the place in it.
    pub name: String,
    pub says: String,
    pub met: Met,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Met {
    /// The contracts of these functions say it together.
    By(Vec<String>),
    /// On purpose, for this reason.
    Not(String),
}

impl Requirement {
    /// Whether the contract of this function is one of those that meet it.
    pub fn names(&self, function: &str) -> bool {
        matches!(&self.met, Met::By(all) if all.iter().any(|name| name == function))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Let {
    pub at: Place,
    pub name: String,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Case {
    pub at: Place,
    pub when: When,
    pub outcome: Outcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum When {
    /// `returns …` on its own, without cases.
    Always,
    If(Expr),
    Otherwise,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Returns(Expr),
    /// Any result, under this name, that meets the condition.
    Such(String, Expr),
    /// It returns nothing, but this is true afterwards.
    Leaves(Expr),
    Raises(String),
    /// The function returns, but the contract does not say what.
    Unspecified,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    pub at: Place,
    pub kind: ExprKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    Number(BigInt),
    Bool(bool),
    Name(String),
    Field(Box<Expr>, String),
    /// A definition or a fixed-width type, applied to arguments.
    Call(String, Vec<Expr>),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    /// `a < b <= c` compares each with the next.
    Compare(Box<Expr>, Vec<(Comparison, Expr)>),
    Negate(Box<Expr>),
    Calculate(Arithmetic, Box<Expr>, Box<Expr>),
    /// `data[i]`
    Element(Box<Expr>, Box<Expr>),
    /// `data[a .. b]`: from `a` up to but not including `b`.
    Slice(Box<Expr>, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `sum of value for low <= name < high`
    Sum(Box<Sum>),
    /// What a parameter was when the function was called.
    Old(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sum {
    pub value: Expr,
    pub low: Expr,
    /// Whether the name can be `low` itself, and `high` itself.
    pub from_low: bool,
    pub to_high: bool,
    pub name: String,
    pub high: Expr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    /// Rounds so that the remainder is never negative.
    Divide,
    Remainder,
    /// The exponent is written as a number.
    Power,
}

impl Expr {
    /// The expressions directly inside this one.
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            ExprKind::Number(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Old(_) => {
                vec![]
            }
            ExprKind::Field(a, _) | ExprKind::Not(a) | ExprKind::Negate(a) => vec![a],
            ExprKind::Call(_, args) => args.iter().collect(),
            ExprKind::And(a, b)
            | ExprKind::Or(a, b)
            | ExprKind::Calculate(_, a, b)
            | ExprKind::Element(a, b) => vec![a, b],
            ExprKind::If(a, b, c) | ExprKind::Slice(a, b, c) => vec![a, b, c],
            ExprKind::Sum(sum) => vec![&sum.value, &sum.low, &sum.high],
            ExprKind::Compare(a, rest) => {
                std::iter::once(&**a).chain(rest.iter().map(|(_, e)| e)).collect()
            }
        }
    }

    /// The names in it, and how many arguments each is given.
    pub(crate) fn uses<'a>(&'a self, into: &mut Vec<(&'a str, usize)>) {
        match &self.kind {
            ExprKind::Name(name) => into.push((name, 0)),
            ExprKind::Call(name, args) => into.push((name, args.len())),
            _ => {}
        }
        self.children().into_iter().for_each(|e| e.uses(into));
    }
}

impl Item {
    /// Every name in its expressions, and how many arguments each is given.
    pub fn uses(&self) -> Vec<(&str, usize)> {
        let mut names = vec![];
        match self {
            Item::Define(d) => return d.uses(),
            Item::Contract(c) => {
                c.lets.iter().for_each(|l| l.value.uses(&mut names));
                c.requires.iter().chain(&c.changes).for_each(|e| e.uses(&mut names));
                for case in &c.cases {
                    if let When::If(e) = &case.when {
                        e.uses(&mut names);
                    }
                    if let Outcome::Returns(e) | Outcome::Such(_, e) | Outcome::Leaves(e) =
                        &case.outcome
                    {
                        e.uses(&mut names);
                    }
                }
            }
            Item::Loop(l) => {
                l.lets.iter().for_each(|l| l.value.uses(&mut names));
                l.keeps.iter().for_each(|e| e.uses(&mut names));
            }
            Item::Type(t) => t.expressions().for_each(|e| e.uses(&mut names)),
            // It names functions, not definitions.
            Item::Requirement(_) => {}
        }
        names
    }
}

impl Type {
    pub fn expressions(&self) -> impl Iterator<Item = &Expr> {
        let positions = self.positions.iter().flat_map(|p| [&p.rest, &p.every]);
        let ring = self.ring.iter().flat_map(|r| [&r.memory, &r.holds]);
        let changes = self.changes.iter().flat_map(|c| c.fields.iter().chain(&c.only));
        let owns = self.owns.iter().flat_map(|o| &o.fields);
        let plays = self.plays.iter().map(|p| &p.of);
        positions.chain(&self.always).chain(ring).chain(changes).chain(owns).chain(plays)
    }
}

impl Define {
    pub fn uses(&self) -> Vec<(&str, usize)> {
        let mut names = vec![];
        self.value.uses(&mut names);
        self.decreases.iter().for_each(|e| e.uses(&mut names));
        names
    }
}
