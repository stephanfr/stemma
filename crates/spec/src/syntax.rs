//! Definitions and contracts as written.

use num_bigint::BigInt;

use crate::Place;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    Define(Define),
    Contract(Contract),
}

impl Item {
    pub fn name(&self) -> &str {
        match self {
            Item::Define(d) => &d.name,
            Item::Contract(c) => &c.function,
        }
    }

    pub fn at(&self) -> Place {
        match self {
            Item::Define(d) => d.at,
            Item::Contract(c) => c.at,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub at: Place,
    pub name: String,
    /// As written, since its spelling belongs to the source language.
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
    pub cases: Vec<Case>,
    /// Why the contract is taken on trust, if it is.
    pub assumed: Option<String>,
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
    /// The exponent is written as a number.
    Power,
}

impl Expr {
    /// The expressions directly inside this one.
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            ExprKind::Number(_) | ExprKind::Bool(_) | ExprKind::Name(_) => vec![],
            ExprKind::Field(a, _) | ExprKind::Not(a) | ExprKind::Negate(a) => vec![a],
            ExprKind::Call(_, args) => args.iter().collect(),
            ExprKind::And(a, b) | ExprKind::Or(a, b) | ExprKind::Calculate(_, a, b) => vec![a, b],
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
                c.requires.iter().for_each(|e| e.uses(&mut names));
                for case in &c.cases {
                    if let When::If(e) = &case.when {
                        e.uses(&mut names);
                    }
                    if let Outcome::Returns(e) = &case.outcome {
                        e.uses(&mut names);
                    }
                }
            }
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
