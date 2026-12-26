//! The text form, written. [`crate::parse`] reads it back to an equal package.

use std::fmt::{self, Display, Formatter, Write};

use crate::ast::*;

/// Words with a meaning of their own where a name could stand. A variable,
/// block or field with such a name is printed in quotes.
pub(crate) const RESERVED: &[&str] = &[
    "alloc",
    "assert",
    "assume",
    "atomic",
    "block",
    "call",
    "check",
    "copy",
    "else",
    "false",
    "fill",
    "free",
    "gap",
    "get",
    "goto",
    "havoc",
    "if",
    "in",
    "indirect",
    "load",
    "locals",
    "loop",
    "new",
    "none",
    "null",
    "raise",
    "raises",
    "rec",
    "reason",
    "return",
    "seq",
    "set",
    "store",
    "switch",
    "then",
    "true",
    "unreachable",
    "with",
    // Operations that take an index: `zext < 64` would read as `zext<64>(x)`.
    "bv",
    "extract",
    "mem_slice",
    "sext",
    "trunc",
    "zext",
];

/// Prints a package in text form.
pub fn print(package: &Package) -> String {
    let mut out = String::new();
    write_package(&mut out, package).expect("writing to a string cannot fail");
    out
}

/// Prints one program. [`crate::core_hash`] hashes this.
pub(crate) fn print_program(program: &Program) -> String {
    let mut out = String::new();
    write_program(&mut out, program).expect("writing to a string cannot fail");
    out
}

/// A name: bare if it looks like one, otherwise quoted.
struct Name<'a>(&'a str);
/// A string that is always quoted.
struct Quoted<'a>(&'a str);
/// A check, exception kind or gap reason, such as `cpp.signed-overflow`.
struct Dotted<'a>(&'a str);
struct Hex<'a>(&'a [u8]);
struct List<'a, T>(&'a [T]);

fn is_word(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl Display for Name<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match is_word(self.0) && !RESERVED.contains(&self.0) {
            true => f.write_str(self.0),
            false => Quoted(self.0).fmt(f),
        }
    }
}

impl Display for Quoted<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.write_char('"')?;
        for c in self.0.chars() {
            match c {
                '"' | '\\' => write!(f, "\\{c}")?,
                '\n' => f.write_str("\\n")?,
                c if c.is_control() => write!(f, "\\u{{{:x}}}", c as u32)?,
                c => f.write_char(c)?,
            }
        }
        f.write_char('"')
    }
}

impl Display for Dotted<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let plain = self.0.split('.').all(|part| part.split('-').all(is_word));
        let first = self.0.split(['.', '-']).next().unwrap_or_default();
        match plain && !RESERVED.contains(&first) {
            true => f.write_str(self.0),
            false => Quoted(self.0).fmt(f),
        }
    }
}

impl Display for Hex<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.write_char('"')?;
        self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))?;
        f.write_char('"')
    }
}

impl<T: Display> Display for List<'_, T> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        for (i, item) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            item.fmt(f)?;
        }
        Ok(())
    }
}

impl Display for Type {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Type::Unit => f.write_str("{}"),
            Type::Bool => f.write_str("bool"),
            Type::Bv(width) => write!(f, "bv{width}"),
            Type::Int => f.write_str("int"),
            Type::Seq(element) => write!(f, "seq<{element}>"),
            Type::Rec(name) => write!(f, "rec {}", Name(name)),
            Type::Ptr => f.write_str("ptr"),
            Type::Mem(bytes) => write!(f, "mem{bytes}"),
            Type::Ref => f.write_str("ref"),
        }
    }
}

impl Display for Location {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let (b, e) = (self.begin, self.end);
        write!(f, "{} {}:{}-{}:{}", Quoted(&self.file), b.line, b.column, e.line, e.column)
    }
}

impl Display for Raise {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        Dotted(&self.kind).fmt(f)?;
        match &self.payload {
            Type::Unit => Ok(()),
            payload => write!(f, "({payload})"),
        }
    }
}

impl Display for Variable {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}: {}", Name(&self.name), self.ty)?;
        if let Some(name) = &self.source_name {
            write!(f, " as {}", Quoted(name))?;
        }
        match &self.refers {
            Some(Refers { ty, what: Referred::Object }) => write!(f, " to {ty}"),
            Some(Refers { ty, what: Referred::Place }) => write!(f, " to place {ty}"),
            Some(Refers { ty, what: Referred::Result }) => write!(f, " to result {ty}"),
            None => Ok(()),
        }
    }
}

/// An expression that needs no parentheses wherever it stands.
struct Atom<'a>(&'a Expr);

impl Display for Atom<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let compound = match self.0 {
            Expr::Op { op, .. } => op.is_symbol(),
            Expr::With { .. } | Expr::RaisedIs(_) | Expr::Int(_) => true,
            _ => false,
        };
        match compound {
            true => write!(f, "({})", self.0),
            false => self.0.fmt(f),
        }
    }
}

impl Display for Expr {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Expr::Var(name) => Name(name).fmt(f),
            Expr::Bool(value) => value.fmt(f),
            Expr::Bv { width, value } => write!(f, "{value}:bv{width}"),
            Expr::Int(value) => value.fmt(f),
            Expr::Unit => f.write_str("{}"),
            Expr::NullPtr => f.write_str("null:ptr"),
            Expr::NullRef => f.write_str("null:ref"),
            Expr::Global(name) => write!(f, "global({})", Name(name)),
            Expr::Seq { element, items } => write!(f, "seq<{element}>[{}]", List(items)),
            Expr::Record { name, fields } => {
                write!(f, "rec {} {{", Name(name))?;
                for (i, (field, value)) in fields.iter().enumerate() {
                    let separator = if i > 0 { "," } else { "" };
                    write!(f, "{separator} {}: {value}", Name(field))?;
                }
                f.write_str(" }")
            }
            Expr::Field { record, field } => write!(f, "{}.{}", Atom(record), Name(field)),
            Expr::With { record, field, value } => {
                write!(f, "{} with {{ {}: {value} }}", Atom(record), Name(field))
            }
            Expr::RaisedIs(kind) => write!(f, "raised_kind() == {}", Quoted(kind)),
            Expr::RaisedValue(kind) => write!(f, "raised_value({})", Quoted(kind)),
            Expr::Op { op, index, args } => match (op.is_symbol(), &args[..]) {
                (true, [arg]) => write!(f, "{}{}", op.text(), Atom(arg)),
                (true, [left, right]) => {
                    let operand = |e: &Expr| match e {
                        // Integers are only wrapped where a sign could confuse.
                        Expr::Int(value) => value.to_string(),
                        e => Atom(e).to_string(),
                    };
                    write!(f, "{} {} {}", operand(left), op.text(), operand(right))
                }
                _ => {
                    f.write_str(op.text())?;
                    if !index.is_empty() {
                        write!(f, "<{}>", List(index))?;
                    }
                    write!(f, "({})", List(args))
                }
            },
        }
    }
}

fn write_package(out: &mut String, k: &Package) -> fmt::Result {
    let h = &k.header;
    writeln!(out, "core {}", h.format_version)?;
    writeln!(out, "adapter {} {}", Quoted(&h.adapter_name), Quoted(&h.adapter_version))?;
    writeln!(out, "language {}", Quoted(&h.language))?;
    let order = match h.byte_order {
        ByteOrder::Little => "little",
        ByteOrder::Big => "big",
    };
    writeln!(out, "target {} {order} pointer {}", Quoted(&h.target), h.pointer_width)?;
    writeln!(out, "revision {}", Quoted(&h.revision))?;
    writeln!(out, "config {} {{", Hex(&h.build_config_hash))?;
    for (key, value) in &h.build_config {
        writeln!(out, "  {} = {}", Quoted(key), Quoted(value))?;
    }
    writeln!(out, "}}")?;

    section(out, &k.checks, |out, _, c| {
        writeln!(out, "check {} {}", Dotted(&c.id), Quoted(&c.description))
    })?;
    section(out, &k.types, |out, _, t| {
        let word = if t.is_object { "object" } else { "record" };
        write!(out, "{word} {} {}", Name(&t.name), Quoted(&t.source_name))?;
        if let Some(l) = t.layout {
            write!(out, " size {} align {}", l.size, l.align)?;
        }
        writeln!(out, " {{")?;
        for field in &t.fields {
            write!(out, "  {}: {}", Name(&field.name), field.ty)?;
            if let Some(offset) = field.offset {
                write!(out, " offset {offset}")?;
            }
            writeln!(out)?;
        }
        writeln!(out, "}}")
    })?;
    section(out, &k.symbols, |out, _, s| {
        let kind = match s.kind {
            SymbolKind::Function => "function",
            SymbolKind::Type => "type",
            SymbolKind::Field => "field",
            SymbolKind::Global => "global",
            SymbolKind::Loop => "loop",
        };
        write!(out, "symbol {} {kind} {}", Quoted(&s.id), Quoted(&s.name))?;
        if let Some(owner) = &s.owner {
            write!(out, " in {}", Quoted(owner))?;
        }
        writeln!(out)?;
        writeln!(out, "  signature {}", Quoted(&s.signature))?;
        writeln!(out, "  at {}", s.location)?;
        writeln!(out, "  hash {}", Hex(&s.source_hash))
    })?;
    section(out, &k.globals, |out, _, g| {
        write!(out, "global {} {}", Name(&g.name), Quoted(&g.source_type))?;
        write!(out, " size {} align {}", g.size, g.align)?;
        if let Some(bytes) = &g.constant {
            write!(out, " constant {}", Hex(bytes))?;
        }
        writeln!(out)
    })?;
    section(out, &k.source_map, |out, i, s| {
        let made_up = if s.synthesized { " synthesized" } else { "" };
        writeln!(out, "source {} {}{made_up}", i + 1, s.location)
    })?;
    section(out, &k.gaps, |out, i, g| {
        write!(out, "gap {} {} {}", i + 1, Dotted(&g.reason), Quoted(&g.explanation))?;
        write!(out, " at {} symbol {}", g.location, Quoted(&g.symbol))?;
        if let Some(instance) = &g.instance {
            write!(out, " program {}", Quoted(instance))?;
        }
        writeln!(out)
    })?;
    section(out, &k.declarations, |out, _, d| {
        write!(out, "declare {} symbol {}", Quoted(&d.instance), Quoted(&d.symbol))?;
        write!(out, " ({}) returns {}", List(&d.params), d.returns)?;
        match d.raises.is_empty() {
            true => writeln!(out),
            false => writeln!(out, " raises {}", List(&d.raises)),
        }
    })?;
    for program in &k.programs {
        writeln!(out)?;
        write_program(out, program)?;
    }
    Ok(())
}

/// Writes a blank line and then every item, or nothing if there are none.
fn section<T>(
    out: &mut String,
    items: &[T],
    write: impl Fn(&mut String, usize, &T) -> fmt::Result,
) -> fmt::Result {
    if !items.is_empty() {
        writeln!(out)?;
    }
    items.iter().enumerate().try_for_each(|(i, item)| write(out, i, item))
}

fn write_program(out: &mut String, m: &Program) -> fmt::Result {
    writeln!(out, "program {} symbol {} {{", Quoted(&m.instance), Quoted(&m.symbol))?;
    match m.view {
        View::Safety => writeln!(out, "  view    safety")?,
        View::Contract => writeln!(out, "  view    contract")?,
        View::Both => {}
    }
    if let Some(hash) = &m.build_hash {
        writeln!(out, "  build   {}", Hex(hash))?;
    }
    if !m.params.is_empty() {
        writeln!(out, "  params  {}", List(&m.params))?;
    }
    writeln!(out, "  returns {}", m.returns)?;
    match m.raises.is_empty() {
        true => writeln!(out, "  raises  none")?,
        false => writeln!(out, "  raises  {}", List(&m.raises))?,
    }
    if !m.locals.is_empty() {
        writeln!(out, "\n  locals  {}", List(&m.locals))?;
    }
    for block in &m.blocks {
        write!(out, "\n  block {}", Name(&block.name))?;
        if let Some(id) = &block.loop_id {
            write!(out, " loop {}", Quoted(id))?;
        }
        writeln!(out, ":")?;
        for s in &block.statements {
            out.push_str("    ");
            write_statement(out, &s.kind)?;
            writeln!(out, "  @{}", s.source)?;
        }
        out.push_str("    ");
        write_ending(out, &block.ending.kind)?;
        writeln!(out, "  @{}", block.ending.source)?;
    }
    writeln!(out, "}}")
}

fn write_statement(out: &mut String, s: &StatementKind) -> fmt::Result {
    if let Some(target) = s.target()
        && !matches!(s, StatementKind::Havoc { .. })
    {
        write!(out, "{} := ", Name(target))?;
    }
    match s {
        StatementKind::Assign { value, .. } => write!(out, "{value}"),
        StatementKind::Havoc { target } => write!(out, "havoc {}", Name(target)),
        StatementKind::Assert { condition, check } => {
            write!(out, "assert {condition}  check {}", Dotted(check))
        }
        StatementKind::Assume { condition, reason } => {
            let reason = match reason {
                AssumeReason::TypeRange => "type-range",
                AssumeReason::Abi => "abi",
                AssumeReason::Allocation => "allocation",
            };
            write!(out, "assume {condition}  reason {reason}")
        }
        StatementKind::Call { callee, args, raises_to, .. } => {
            match callee {
                Callee::Direct(name) => write!(out, "call {}", Quoted(name))?,
                Callee::Indirect(Expr::Var(name)) => write!(out, "call indirect {}", Name(name))?,
                Callee::Indirect(e) => write!(out, "call indirect ({e})")?,
            }
            write!(out, "({})", List(args))?;
            match raises_to {
                Some(block) => write!(out, " raises to {}", Name(block)),
                None => Ok(()),
            }
        }
        StatementKind::Load { ty, pointer, .. } => write!(out, "load {ty}, {pointer}"),
        StatementKind::Store { ty, pointer, value } => {
            write!(out, "store {ty}, {pointer}, {value}")
        }
        StatementKind::Alloc { size, align, kind, .. } => {
            let kind = match kind {
                RegionKind::Stack => "stack",
                RegionKind::Heap => "heap",
                RegionKind::Global => "global",
            };
            write!(out, "alloc {size}, {align}, {kind}")
        }
        StatementKind::Copy { destination, source, count } => {
            write!(out, "copy {destination}, {source}, {count}")
        }
        StatementKind::Fill { destination, byte, count } => {
            write!(out, "fill {destination}, {byte}, {count}")
        }
        StatementKind::Free { pointer } => write!(out, "free {pointer}"),
        StatementKind::Get { reference, object, field, .. } => {
            write!(out, "get {}.{} in {}", Atom(reference), Name(field), Name(object))
        }
        StatementKind::Set { reference, object, field, value } => {
            write!(out, "set {}.{} in {}", Atom(reference), Name(field), Name(object))?;
            write!(out, " := {value}")
        }
        StatementKind::New { object, .. } => write!(out, "new {}", Name(object)),
        StatementKind::Gap { gap } => write!(out, "gap {gap}"),
        StatementKind::Atomic(a) => {
            write!(out, "atomic {} {}", a.action.text(), a.order.text())?;
            if let Some(failure) = a.failure {
                write!(out, " else {}", failure.text())?;
            }
            write!(out, " {}, {}", a.ty, a.pointer)?;
            a.args.iter().try_for_each(|e| write!(out, ", {e}"))
        }
    }
}

fn write_ending(out: &mut String, e: &EndingKind) -> fmt::Result {
    match e {
        EndingKind::Goto(block) => write!(out, "goto {}", Name(block)),
        EndingKind::If { condition, then, otherwise } => {
            write!(out, "if {condition} then {} else {}", Name(then), Name(otherwise))
        }
        EndingKind::Switch { value, cases, otherwise } => {
            write!(out, "switch {} {{ ", Atom(value))?;
            for (value, block) in cases {
                write!(out, "{value}: {}, ", Name(block))?;
            }
            write!(out, "else: {} }}", Name(otherwise))
        }
        EndingKind::Return(value) => write!(out, "return {value}"),
        EndingKind::Raise { kind, payload } => write!(out, "raise {}, {payload}", Quoted(kind)),
        EndingKind::Unreachable { check } => write!(out, "unreachable check {}", Dotted(check)),
    }
}
