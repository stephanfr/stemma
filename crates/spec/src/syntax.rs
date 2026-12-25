//! Definitions and contracts as written.

use num_bigint::BigInt;

use crate::Place;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Define(Define),
    Contract(Contract),
    Loop(Loop),
    Type(Type),
}

impl Item {
    /// For a loop, that of its function.
    pub fn name(&self) -> &str {
        match self {
            Item::Define(d) => &d.name,
            Item::Contract(c) => &c.function,
            Item::Loop(l) => &l.function,
            Item::Type(t) => &t.name,
        }
    }

    pub fn at(&self) -> Place {
        match self {
            Item::Define(d) => d.at,
            Item::Contract(c) => c.at,
            Item::Loop(l) => l.at,
            Item::Type(t) => t.at,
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
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Contract {
    pub at: Place,
    /// The function's full name in the source language.
    pub function: String,
    pub params: Vec<Param>,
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
    pub always: Vec<Expr>,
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
            ExprKind::If(a, b, c) => vec![a, b, c],
            ExprKind::Sum(sum) => vec![&sum.value, &sum.low, &sum.high],
            ExprKind::Compare(a, rest) => {
                std::iter::once(&**a).chain(rest.iter().map(|(_, e)| e)).collect()
            }
        }
    }

    /// The names in it, and how many arguments each is given.
    fn uses<'a>(&'a self, into: &mut Vec<(&'a str, usize)>) {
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
            Item::Type(t) => t.always.iter().for_each(|e| e.uses(&mut names)),
        }
        names
    }
}

impl Define {
    pub fn uses(&self) -> Vec<(&str, usize)> {
        let mut names = vec![];
        self.value.uses(&mut names);
        names
    }
}
