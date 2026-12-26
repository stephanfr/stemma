//! The syntax tree of a package, shared by the binary and text forms.

pub use num_bigint::{BigInt, BigUint};

use crate::ops::Op;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub header: Header,
    pub checks: Vec<Check>,
    pub types: Vec<TypeDef>,
    pub symbols: Vec<Symbol>,
    pub globals: Vec<Global>,
    pub declarations: Vec<Declaration>,
    pub programs: Vec<Program>,
    /// `@n` refers to entry `n - 1`.
    pub source_map: Vec<SourceEntry>,
    /// `gap n` refers to entry `n - 1`.
    pub gaps: Vec<Gap>,
}

pub type Hash = [u8; 32];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    pub format_version: u32,
    pub adapter_name: String,
    pub adapter_version: String,
    pub language: String,
    pub target: String,
    pub byte_order: ByteOrder,
    pub pointer_width: u32,
    pub build_config: Vec<(String, String)>,
    pub build_config_hash: Hash,
    pub revision: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ByteOrder {
    Little,
    Big,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Check {
    pub id: String,
    pub description: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDef {
    pub name: String,
    pub source_name: String,
    pub is_object: bool,
    pub layout: Option<Layout>,
    pub fields: Vec<Field>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: Type,
    pub offset: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    /// `{}`, the type with one value. Functions that return nothing return it.
    Unit,
    Bool,
    Bv(u32),
    Int,
    Seq(Box<Type>),
    Rec(String),
    Ptr,
    Mem(u32),
    Ref,
}

impl Type {
    /// The bytes it takes in memory, if it can be there.
    pub fn size(&self, package: &Package) -> Option<u64> {
        match self {
            Type::Bool => Some(1),
            Type::Bv(width) if width % 8 == 0 => Some(u64::from(width / 8)),
            Type::Ptr => Some(u64::from(package.header.pointer_width / 8)),
            Type::Mem(size) => Some(u64::from(*size)),
            Type::Rec(name) => {
                package.types.iter().find(|t| t.name == *name)?.layout.map(|l| l.size)
            }
            _ => None,
        }
    }

    /// Whether a value of this type is or has a pointer.
    pub fn holds_pointers(&self, package: &Package) -> bool {
        match self {
            Type::Ptr => true,
            Type::Rec(name) => {
                let def = package.types.iter().find(|t| t.name == *name);
                def.is_some_and(|t| t.fields.iter().any(|f| f.ty.holds_pointers(package)))
            }
            Type::Seq(element) => element.holds_pointers(package),
            _ => false,
        }
    }
}

impl TypeDef {
    /// The fields that are for sure there: not those that share their bytes
    /// with others, of which only one is.
    pub fn sole_fields(&self, package: &Package) -> Vec<&Field> {
        let span = |f: &Field| Some((f.offset?, f.offset? + f.ty.size(package)?));
        let apart = |f: &&Field| {
            let others = self.fields.iter().filter(|o| o.name != f.name);
            let Some((start, end)) = span(f) else { return true };
            others.filter_map(span).all(|(a, b)| b <= start || end <= a)
        };
        self.fields.iter().filter(apart).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub id: String,
    pub kind: SymbolKind,
    pub name: String,
    pub signature: String,
    pub location: Location,
    pub source_hash: Hash,
    /// The function of a loop, or the type of a field. Others have none.
    pub owner: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SymbolKind {
    Function,
    Type,
    Field,
    Global,
    Loop,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub file: String,
    pub begin: Position,
    pub end: Position,
}

/// Counted from 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Position {
    pub line: u32,
    pub column: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Global {
    pub name: String,
    pub source_type: String,
    pub size: u64,
    pub align: u64,
    pub constant: Option<Vec<u8>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Declaration {
    pub instance: String,
    pub symbol: String,
    pub params: Vec<Type>,
    pub returns: Type,
    pub raises: Vec<Raise>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Raise {
    pub kind: String,
    pub payload: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub instance: String,
    pub symbol: String,
    pub view: View,
    pub build_hash: Option<Hash>,
    pub params: Vec<Variable>,
    pub returns: Type,
    pub raises: Vec<Raise>,
    pub locals: Vec<Variable>,
    pub blocks: Vec<Block>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum View {
    Safety,
    Contract,
    /// One program that serves for both.
    Both,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variable {
    pub name: String,
    pub ty: Type,
    pub source_name: Option<String>,
    /// Only for pointers that a program is given.
    pub refers: Option<Refers>,
}

/// What a pointer is known to refer to when the program starts. Callers have to
/// prove it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refers {
    pub ty: Type,
    pub what: Referred,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Referred {
    /// A complete object of this type.
    Object,
    /// Memory for one that is not made yet.
    Place,
    /// The same, for the function's result. It shares no memory with anything
    /// else that the function can reach.
    Result,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub name: String,
    pub loop_id: Option<String>,
    pub statements: Vec<Statement>,
    pub ending: Ending,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Statement {
    pub source: u32,
    pub kind: StatementKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatementKind {
    Assign { target: String, value: Expr },
    Havoc { target: String },
    Assert { condition: Expr, check: String },
    Assume { condition: Expr, reason: AssumeReason },
    Call { target: Option<String>, callee: Callee, args: Vec<Expr>, raises_to: Option<String> },
    Load { target: String, ty: Type, pointer: Expr },
    Store { ty: Type, pointer: Expr, value: Expr },
    Alloc { target: String, size: Expr, align: u64, kind: RegionKind },
    Copy { destination: Expr, source: Expr, count: Expr },
    Fill { destination: Expr, byte: Expr, count: Expr },
    Free { pointer: Expr },
    Get { target: String, reference: Expr, object: String, field: String },
    Set { reference: Expr, object: String, field: String, value: Expr },
    New { target: String, object: String },
    Gap { gap: u32 },
    Atomic(Box<Atomic>),
}

/// Reads or writes byte memory in one step, as other tasks see it. What was
/// there before is assigned to the target. Only a `Store` has none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Atomic {
    pub target: Option<String>,
    pub action: Action,
    pub order: Order,
    /// Of a `CompareExchange` that finds something else.
    pub failure: Option<Order>,
    pub ty: Type,
    pub pointer: Expr,
    /// As many as the action takes.
    pub args: Vec<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    Load,
    Store,
    Exchange,
    /// Adds a number, and wraps around.
    Add,
    /// Sets the bits that are set in a number.
    Or,
    /// Writes its second value if the first is there.
    CompareExchange,
}

impl Action {
    pub const ALL: [(&str, Action); 6] = [
        ("load", Action::Load),
        ("store", Action::Store),
        ("exchange", Action::Exchange),
        ("add", Action::Add),
        ("or", Action::Or),
        ("compare_exchange", Action::CompareExchange),
    ];

    pub fn args(self) -> usize {
        match self {
            Action::Load => 0,
            Action::Store | Action::Exchange | Action::Add | Action::Or => 1,
            Action::CompareExchange => 2,
        }
    }

    pub fn text(self) -> &'static str {
        Action::ALL.iter().find(|(_, a)| *a == self).expect("all are there").0
    }
}

/// What an atomic operation says about the order of others, as in C++.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcquireRelease,
    SequentiallyConsistent,
}

impl Order {
    pub const ALL: [(&str, Order); 5] = [
        ("relaxed", Order::Relaxed),
        ("acquire", Order::Acquire),
        ("release", Order::Release),
        ("acq_rel", Order::AcquireRelease),
        ("seq_cst", Order::SequentiallyConsistent),
    ];

    pub fn text(self) -> &'static str {
        Order::ALL.iter().find(|(_, o)| *o == self).expect("all are there").0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Callee {
    Direct(String),
    Indirect(Expr),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssumeReason {
    TypeRange,
    Abi,
    Allocation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegionKind {
    Stack,
    Heap,
    Global,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ending {
    pub source: u32,
    pub kind: EndingKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EndingKind {
    Goto(String),
    If { condition: Expr, then: String, otherwise: String },
    Switch { value: Expr, cases: Vec<(BigUint, String)>, otherwise: String },
    Return(Expr),
    Raise { kind: String, payload: Expr },
    Unreachable { check: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Var(String),
    Bool(bool),
    Bv {
        width: u32,
        value: BigUint,
    },
    Int(BigInt),
    Unit,
    NullPtr,
    NullRef,
    /// The address of a global.
    Global(String),
    Seq {
        element: Type,
        items: Vec<Expr>,
    },
    Record {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    Field {
        record: Box<Expr>,
        field: String,
    },
    /// A copy of a record with one field changed.
    With {
        record: Box<Expr>,
        field: String,
        value: Box<Expr>,
    },
    /// Whether the exceptional exit being handled has this kind.
    RaisedIs(String),
    /// Its payload. Only meaningful if the exit has this kind.
    RaisedValue(String),
    Op {
        op: Op,
        index: Vec<u32>,
        args: Vec<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceEntry {
    pub location: Location,
    pub synthesized: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Gap {
    pub reason: String,
    pub explanation: String,
    pub location: Location,
    pub symbol: String,
    /// `None` if the whole function was not translated.
    pub instance: Option<String>,
}

impl Expr {
    /// The expressions directly inside this one.
    pub fn children(&self) -> Vec<&Expr> {
        match self {
            Expr::Var(_)
            | Expr::Bool(_)
            | Expr::Bv { .. }
            | Expr::Int(_)
            | Expr::Unit
            | Expr::NullPtr
            | Expr::NullRef
            | Expr::Global(_)
            | Expr::RaisedIs(_)
            | Expr::RaisedValue(_) => vec![],
            Expr::Seq { items, .. } => items.iter().collect(),
            Expr::Record { fields, .. } => fields.iter().map(|(_, e)| e).collect(),
            Expr::Field { record, .. } => vec![record],
            Expr::With { record, value, .. } => vec![record, value],
            Expr::Op { args, .. } => args.iter().collect(),
        }
    }
}

impl StatementKind {
    /// The local that this statement assigns, if any.
    pub fn target(&self) -> Option<&str> {
        match self {
            StatementKind::Assign { target, .. }
            | StatementKind::Havoc { target }
            | StatementKind::Load { target, .. }
            | StatementKind::Alloc { target, .. }
            | StatementKind::Get { target, .. }
            | StatementKind::New { target, .. } => Some(target),
            StatementKind::Call { target, .. } => target.as_deref(),
            StatementKind::Atomic(a) => a.target.as_deref(),
            StatementKind::Assert { .. }
            | StatementKind::Assume { .. }
            | StatementKind::Store { .. }
            | StatementKind::Copy { .. }
            | StatementKind::Fill { .. }
            | StatementKind::Free { .. }
            | StatementKind::Set { .. }
            | StatementKind::Gap { .. } => None,
        }
    }

    /// The expressions this statement evaluates.
    pub fn exprs(&self) -> Vec<&Expr> {
        match self {
            StatementKind::Assign { value, .. } => vec![value],
            StatementKind::Assert { condition, .. } | StatementKind::Assume { condition, .. } => {
                vec![condition]
            }
            StatementKind::Call { callee, args, .. } => {
                let pointer = match callee {
                    Callee::Direct(_) => None,
                    Callee::Indirect(e) => Some(e),
                };
                pointer.into_iter().chain(args).collect()
            }
            StatementKind::Load { pointer, .. } | StatementKind::Free { pointer } => vec![pointer],
            StatementKind::Store { pointer, value, .. } => vec![pointer, value],
            StatementKind::Alloc { size, .. } => vec![size],
            StatementKind::Atomic(a) => [&a.pointer].into_iter().chain(&a.args).collect(),
            StatementKind::Copy { destination, source, count } => vec![destination, source, count],
            StatementKind::Fill { destination, byte, count } => vec![destination, byte, count],
            StatementKind::Get { reference, .. } => vec![reference],
            StatementKind::Set { reference, value, .. } => vec![reference, value],
            StatementKind::Havoc { .. } | StatementKind::New { .. } | StatementKind::Gap { .. } => {
                vec![]
            }
        }
    }
}

impl EndingKind {
    /// The blocks this ending can continue at.
    pub fn targets(&self) -> Vec<&str> {
        match self {
            EndingKind::Goto(block) => vec![block],
            EndingKind::If { then, otherwise, .. } => vec![then, otherwise],
            EndingKind::Switch { cases, otherwise, .. } => cases
                .iter()
                .map(|(_, block)| block)
                .chain([otherwise])
                .map(String::as_str)
                .collect(),
            EndingKind::Return(_) | EndingKind::Raise { .. } | EndingKind::Unreachable { .. } => {
                vec![]
            }
        }
    }

    /// The expression this ending evaluates, if any.
    pub fn expr(&self) -> Option<&Expr> {
        match self {
            EndingKind::If { condition: e, .. }
            | EndingKind::Switch { value: e, .. }
            | EndingKind::Return(e)
            | EndingKind::Raise { payload: e, .. } => Some(e),
            EndingKind::Goto(_) | EndingKind::Unreachable { .. } => None,
        }
    }
}
