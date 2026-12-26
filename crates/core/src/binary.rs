//! Conversion between the syntax tree and Protocol Buffers.
//!
//! Decoding checks that every message is complete and well formed. Whether
//! the package makes sense is the validator's job.

use std::str::FromStr;

use prost::Message;

use crate::ast::*;
use crate::ops::Op;
use crate::{Error, FORMAT_VERSION, limits, proto as p};

type Result<T> = std::result::Result<T, Error>;

fn bad<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::Decode(message.into()))
}

fn need<T>(value: Option<T>, what: &str) -> Result<T> {
    value.ok_or_else(|| Error::Decode(format!("missing {what}")))
}

fn optional(text: String) -> Option<String> {
    (!text.is_empty()).then_some(text)
}

/// Decodes a package without validating it.
pub fn decode(bytes: &[u8]) -> Result<Package> {
    if bytes.len() > limits::PACKAGE_BYTES {
        return bad("the file is too large");
    }
    let message = p::Package::decode(bytes).map_err(|e| Error::Decode(e.to_string()))?;
    // Check this first: another version may not even have the same fields.
    let version = need(message.header.as_ref(), "header")?.format_version;
    if version != FORMAT_VERSION {
        return bad(format!("format version {version} is not supported"));
    }
    // The decoder skips fields it does not know. Nothing may be dropped
    // silently, so compare lengths to find out whether it skipped any.
    if message.encoded_len() != bytes.len() {
        return bad("it contains fields that format version 1 does not define");
    }
    package(message)
}

/// Encodes a package.
pub fn encode(package: &Package) -> Vec<u8> {
    package_out(package).encode_to_vec()
}

fn all<A, B>(items: Vec<A>, f: impl Fn(A) -> Result<B>) -> Result<Vec<B>> {
    items.into_iter().map(f).collect()
}

fn hash(bytes: Vec<u8>, what: &str) -> Result<Hash> {
    bytes.try_into().map_err(|_| Error::Decode(format!("{what} is not a SHA-256 hash")))
}

fn package(m: p::Package) -> Result<Package> {
    Ok(Package {
        header: header(need(m.header, "header")?)?,
        checks: all(m.checks, |c| Ok(Check { id: c.id, description: c.description }))?,
        types: all(m.types, type_def)?,
        symbols: all(m.symbols, symbol)?,
        globals: all(m.globals, |g| {
            Ok(Global {
                name: g.name,
                source_type: g.source_type,
                size: g.size,
                align: g.align,
                constant: g.constant,
            })
        })?,
        declarations: all(m.declarations, |d| {
            Ok(Declaration {
                instance: d.instance,
                symbol: d.symbol,
                params: all(d.params, |t| ty(t, 0))?,
                returns: some_ty(d.returns)?,
                raises: all(d.raises, raise)?,
            })
        })?,
        programs: all(m.programs, program)?,
        source_map: all(m.source_map, |s| {
            Ok(SourceEntry { location: location(s.location)?, synthesized: s.synthesized })
        })?,
        gaps: all(m.gaps, |g| {
            Ok(Gap {
                reason: g.reason,
                explanation: g.explanation,
                location: location(g.location)?,
                symbol: g.symbol,
                instance: optional(g.instance),
            })
        })?,
    })
}

fn header(h: p::Header) -> Result<Header> {
    Ok(Header {
        format_version: h.format_version,
        byte_order: match h.byte_order() {
            p::ByteOrder::Little => ByteOrder::Little,
            p::ByteOrder::Big => ByteOrder::Big,
            p::ByteOrder::Unspecified => return bad("missing or unknown byte order"),
        },
        adapter_name: h.adapter_name,
        adapter_version: h.adapter_version,
        language: h.language,
        target: h.target,
        pointer_width: h.pointer_width,
        build_config: h.build_config.into_iter().map(|s| (s.key, s.value)).collect(),
        build_config_hash: hash(h.build_config_hash, "the build configuration hash")?,
        revision: h.revision,
    })
}

fn type_def(t: p::TypeDef) -> Result<TypeDef> {
    Ok(TypeDef {
        name: t.name,
        source_name: t.source_name,
        is_object: t.is_object,
        layout: t.layout.map(|l| Layout { size: l.size, align: l.align }),
        fields: all(t.fields, |f| {
            Ok(Field { name: f.name, ty: some_ty(f.r#type)?, offset: f.offset })
        })?,
    })
}

fn some_ty(t: Option<p::Type>) -> Result<Type> {
    ty(need(t, "type")?, 0)
}

fn ty(t: p::Type, depth: usize) -> Result<Type> {
    use p::r#type::Kind;
    if depth > limits::TYPE_DEPTH {
        return bad("a type is nested too deeply");
    }
    Ok(match need(t.kind, "type")? {
        Kind::Unit(_) => Type::Unit,
        Kind::Bool(_) => Type::Bool,
        Kind::Bv(width) => Type::Bv(width),
        Kind::Int(_) => Type::Int,
        Kind::Seq(element) => Type::Seq(Box::new(ty(*element, depth + 1)?)),
        Kind::Rec(name) => Type::Rec(name),
        Kind::Ptr(_) => Type::Ptr,
        Kind::Mem(bytes) => Type::Mem(bytes),
        Kind::Ref(_) => Type::Ref,
    })
}

fn symbol(s: p::Symbol) -> Result<Symbol> {
    Ok(Symbol {
        kind: match s.kind() {
            p::SymbolKind::Function => SymbolKind::Function,
            p::SymbolKind::Type => SymbolKind::Type,
            p::SymbolKind::Field => SymbolKind::Field,
            p::SymbolKind::Global => SymbolKind::Global,
            p::SymbolKind::Loop => SymbolKind::Loop,
            p::SymbolKind::Unspecified => return bad("missing or unknown symbol kind"),
        },
        id: s.id,
        name: s.name,
        signature: s.signature,
        location: location(s.location)?,
        source_hash: hash(s.source_hash, "a source hash")?,
        owner: (!s.owner.is_empty()).then_some(s.owner),
    })
}

fn location(l: Option<p::Location>) -> Result<Location> {
    let l = need(l, "location")?;
    Ok(Location {
        file: l.file,
        begin: Position { line: l.begin_line, column: l.begin_column },
        end: Position { line: l.end_line, column: l.end_column },
    })
}

fn raise(r: p::Raise) -> Result<Raise> {
    Ok(Raise { kind: r.kind, payload: some_ty(r.payload)? })
}

fn variable(v: p::Variable) -> Result<Variable> {
    let refers = v.refers.map(|r| {
        let what = match r.what() {
            p::Referred::Object => Referred::Object,
            p::Referred::Place => Referred::Place,
            p::Referred::Result => Referred::Result,
            p::Referred::Unspecified => return bad("missing or unknown kind of reference"),
        };
        Ok(Refers { ty: some_ty(r.r#type)?, what })
    });
    Ok(Variable {
        name: v.name,
        ty: some_ty(v.r#type)?,
        source_name: optional(v.source_name),
        refers: refers.transpose()?,
    })
}

fn program(m: p::Program) -> Result<Program> {
    Ok(Program {
        view: match m.view() {
            p::View::Safety => View::Safety,
            p::View::Contract => View::Contract,
            p::View::Both => View::Both,
            p::View::Unspecified => return bad("missing or unknown view"),
        },
        instance: m.instance,
        symbol: m.symbol,
        build_hash: match m.build_hash.is_empty() {
            true => None,
            false => Some(hash(m.build_hash, "a build hash")?),
        },
        params: all(m.params, variable)?,
        returns: some_ty(m.returns)?,
        raises: all(m.raises, raise)?,
        locals: all(m.locals, variable)?,
        blocks: all(m.blocks, |b| {
            Ok(Block {
                name: b.name,
                loop_id: optional(b.r#loop),
                statements: all(b.statements, statement)?,
                ending: ending(need(b.ending, "block ending")?)?,
            })
        })?,
    })
}

fn statement(s: p::Statement) -> Result<Statement> {
    use p::statement::Kind;
    let kind = match need(s.kind, "statement (or it is of an unknown kind)")? {
        Kind::Assign(s) => StatementKind::Assign { target: s.target, value: some_expr(s.value)? },
        Kind::Havoc(target) => StatementKind::Havoc { target },
        Kind::Assert(s) => {
            StatementKind::Assert { condition: some_expr(s.condition)?, check: s.check }
        }
        Kind::Assume(s) => StatementKind::Assume {
            reason: match s.reason() {
                p::AssumeReason::TypeRange => AssumeReason::TypeRange,
                p::AssumeReason::Abi => AssumeReason::Abi,
                p::AssumeReason::Allocation => AssumeReason::Allocation,
                p::AssumeReason::Unspecified => {
                    return bad("missing or unknown reason for an assumption");
                }
            },
            condition: some_expr(s.condition)?,
        },
        Kind::Call(s) => StatementKind::Call {
            target: optional(s.target),
            callee: match need(s.callee, "callee")? {
                p::call::Callee::Direct(name) => Callee::Direct(name),
                p::call::Callee::Indirect(e) => Callee::Indirect(expr(e, 0)?),
            },
            args: all(s.args, |e| expr(e, 0))?,
            raises_to: optional(s.raises_to),
        },
        Kind::Load(s) => StatementKind::Load {
            target: s.target,
            ty: some_ty(s.r#type)?,
            pointer: some_expr(s.pointer)?,
        },
        Kind::Store(s) => StatementKind::Store {
            ty: some_ty(s.r#type)?,
            pointer: some_expr(s.pointer)?,
            value: some_expr(s.value)?,
        },
        Kind::Alloc(s) => StatementKind::Alloc {
            kind: match s.kind() {
                p::RegionKind::Stack => RegionKind::Stack,
                p::RegionKind::Heap => RegionKind::Heap,
                p::RegionKind::Global => RegionKind::Global,
                p::RegionKind::Unspecified => return bad("missing or unknown region kind"),
            },
            target: s.target,
            size: some_expr(s.size)?,
            align: s.align,
        },
        Kind::Atomic(s) => StatementKind::Atomic(Box::new(Atomic {
            action: match s.action() {
                p::Action::Load => Action::Load,
                p::Action::Store => Action::Store,
                p::Action::Exchange => Action::Exchange,
                p::Action::Add => Action::Add,
                p::Action::Or => Action::Or,
                p::Action::CompareExchange => Action::CompareExchange,
                p::Action::Unspecified => return bad("missing or unknown atomic action"),
            },
            order: match order(s.order()) {
                Some(order) => order,
                None => return bad("missing order of an atomic operation"),
            },
            // One that is not known must not look like none.
            failure: match s.failure {
                0 => None,
                n => match p::Order::try_from(n) {
                    Ok(o) => order(o),
                    Err(_) => return bad("unknown order of an atomic operation"),
                },
            },
            target: optional(s.target),
            ty: some_ty(s.r#type)?,
            pointer: some_expr(s.pointer)?,
            args: all(s.args, |e| expr(e, 0))?,
        })),
        Kind::Copy(s) => StatementKind::Copy {
            destination: some_expr(s.destination)?,
            source: some_expr(s.source)?,
            count: some_expr(s.count)?,
        },
        Kind::Fill(s) => StatementKind::Fill {
            destination: some_expr(s.destination)?,
            byte: some_expr(s.byte)?,
            count: some_expr(s.count)?,
        },
        Kind::Free(pointer) => StatementKind::Free { pointer: expr(pointer, 0)? },
        Kind::Get(s) => StatementKind::Get {
            target: s.target,
            reference: some_expr(s.reference)?,
            object: s.object,
            field: s.field,
        },
        Kind::Set(s) => StatementKind::Set {
            reference: some_expr(s.reference)?,
            object: s.object,
            field: s.field,
            value: some_expr(s.value)?,
        },
        Kind::New(s) => StatementKind::New { target: s.target, object: s.object },
        Kind::Gap(gap) => StatementKind::Gap { gap },
    };
    Ok(Statement { source: s.source, kind })
}

fn ending(e: p::Ending) -> Result<Ending> {
    use p::ending::Kind;
    let kind = match need(e.kind, "block ending (or it is of an unknown kind)")? {
        Kind::Goto(block) => EndingKind::Goto(block),
        Kind::If(e) => {
            EndingKind::If { condition: some_expr(e.condition)?, then: e.then, otherwise: e.r#else }
        }
        Kind::Switch(e) => EndingKind::Switch {
            value: some_expr(e.value)?,
            cases: all(e.cases, |c| Ok((number(&c.value)?, c.block)))?,
            otherwise: e.r#else,
        },
        Kind::Return(e) => EndingKind::Return(expr(e, 0)?),
        Kind::Raise(e) => EndingKind::Raise { kind: e.kind, payload: some_expr(e.payload)? },
        Kind::Unreachable(check) => EndingKind::Unreachable { check },
    };
    Ok(Ending { source: e.source, kind })
}

/// Reads a decimal number, accepting only the way it would be printed.
fn number<T: FromStr + ToString>(text: &str) -> Result<T> {
    if text.len() <= limits::DIGITS
        && let Ok(value) = text.parse::<T>()
        && value.to_string() == text
    {
        return Ok(value);
    }
    bad("a constant is not a plain decimal number, or is too long")
}

fn some_expr(e: Option<p::Expr>) -> Result<Expr> {
    expr(need(e, "expression")?, 0)
}

fn expr(mut e: p::Expr, depth: usize) -> Result<Expr> {
    if depth >= limits::EXPR_DEPTH {
        return bad("an expression is nested too deeply");
    }
    // Take out each part that this kind of expression uses. Whatever is left
    // at the end does not belong there.
    let mut args: Vec<Expr> = all(std::mem::take(&mut e.args), |a| expr(a, depth + 1))?;
    let mut arg = || match args.is_empty() {
        true => bad("an expression lacks an argument"),
        false => Ok(Box::new(args.remove(0))),
    };
    let result = match e.op() {
        p::Op::Unspecified => return bad("missing or unknown operator"),
        p::Op::Var => Expr::Var(std::mem::take(&mut e.name)),
        p::Op::True => Expr::Bool(true),
        p::Op::False => Expr::Bool(false),
        p::Op::Bv => match std::mem::take(&mut e.index)[..] {
            [width] => Expr::Bv { width, value: number(&std::mem::take(&mut e.value))? },
            _ => return bad("a fixed-width constant needs exactly one width"),
        },
        p::Op::Int => Expr::Int(number(&std::mem::take(&mut e.value))?),
        p::Op::Unit => Expr::Unit,
        p::Op::NullPtr => Expr::NullPtr,
        p::Op::NullRef => Expr::NullRef,
        p::Op::Global => Expr::Global(std::mem::take(&mut e.name)),
        p::Op::Seq => {
            Expr::Seq { element: some_ty(e.r#type.take())?, items: std::mem::take(&mut args) }
        }
        p::Op::Record => {
            let (names, values) = (std::mem::take(&mut e.fields), std::mem::take(&mut args));
            if names.len() != values.len() {
                return bad("a record has a different number of fields and values");
            }
            Expr::Record {
                name: std::mem::take(&mut e.name),
                fields: names.into_iter().zip(values).collect(),
            }
        }
        p::Op::Field => Expr::Field { record: arg()?, field: std::mem::take(&mut e.name) },
        p::Op::With => {
            Expr::With { record: arg()?, value: arg()?, field: std::mem::take(&mut e.name) }
        }
        p::Op::RaisedIs => Expr::RaisedIs(std::mem::take(&mut e.name)),
        p::Op::RaisedValue => Expr::RaisedValue(std::mem::take(&mut e.name)),
        other => {
            let op = need(Op::from_proto(other), "operator")?;
            if args.len() != op.args() || e.index.len() != op.indexes() {
                return bad(format!("`{}` has the wrong number of arguments", op.text()));
            }
            Expr::Op { op, index: std::mem::take(&mut e.index), args: std::mem::take(&mut args) }
        }
    };
    let unused = p::Expr { op: e.op, ..Default::default() };
    if e != unused || !args.is_empty() {
        return bad("an expression has parts that its operator does not use");
    }
    Ok(result)
}

fn package_out(k: &Package) -> p::Package {
    p::Package {
        header: Some(p::Header {
            format_version: k.header.format_version,
            adapter_name: k.header.adapter_name.clone(),
            adapter_version: k.header.adapter_version.clone(),
            language: k.header.language.clone(),
            target: k.header.target.clone(),
            byte_order: match k.header.byte_order {
                ByteOrder::Little => p::ByteOrder::Little,
                ByteOrder::Big => p::ByteOrder::Big,
            } as i32,
            pointer_width: k.header.pointer_width,
            build_config: k
                .header
                .build_config
                .iter()
                .map(|(key, value)| p::Setting { key: key.clone(), value: value.clone() })
                .collect(),
            build_config_hash: k.header.build_config_hash.to_vec(),
            revision: k.header.revision.clone(),
        }),
        checks: k
            .checks
            .iter()
            .map(|c| p::Check { id: c.id.clone(), description: c.description.clone() })
            .collect(),
        types: k.types.iter().map(type_def_out).collect(),
        symbols: k
            .symbols
            .iter()
            .map(|s| p::Symbol {
                id: s.id.clone(),
                kind: match s.kind {
                    SymbolKind::Function => p::SymbolKind::Function,
                    SymbolKind::Type => p::SymbolKind::Type,
                    SymbolKind::Field => p::SymbolKind::Field,
                    SymbolKind::Global => p::SymbolKind::Global,
                    SymbolKind::Loop => p::SymbolKind::Loop,
                } as i32,
                name: s.name.clone(),
                signature: s.signature.clone(),
                location: Some(location_out(&s.location)),
                source_hash: s.source_hash.to_vec(),
                owner: s.owner.clone().unwrap_or_default(),
            })
            .collect(),
        globals: k
            .globals
            .iter()
            .map(|g| p::Global {
                name: g.name.clone(),
                source_type: g.source_type.clone(),
                size: g.size,
                align: g.align,
                constant: g.constant.clone(),
            })
            .collect(),
        declarations: k
            .declarations
            .iter()
            .map(|d| p::Declaration {
                instance: d.instance.clone(),
                symbol: d.symbol.clone(),
                params: d.params.iter().map(ty_out).collect(),
                returns: Some(ty_out(&d.returns)),
                raises: d.raises.iter().map(raise_out).collect(),
            })
            .collect(),
        programs: k.programs.iter().map(program_out).collect(),
        source_map: k
            .source_map
            .iter()
            .map(|s| p::SourceEntry {
                location: Some(location_out(&s.location)),
                synthesized: s.synthesized,
            })
            .collect(),
        gaps: k
            .gaps
            .iter()
            .map(|g| p::Gap {
                reason: g.reason.clone(),
                explanation: g.explanation.clone(),
                location: Some(location_out(&g.location)),
                symbol: g.symbol.clone(),
                instance: g.instance.clone().unwrap_or_default(),
            })
            .collect(),
    }
}

fn type_def_out(t: &TypeDef) -> p::TypeDef {
    p::TypeDef {
        name: t.name.clone(),
        source_name: t.source_name.clone(),
        is_object: t.is_object,
        layout: t.layout.map(|l| p::Layout { size: l.size, align: l.align }),
        fields: t
            .fields
            .iter()
            .map(|f| p::Field {
                name: f.name.clone(),
                r#type: Some(ty_out(&f.ty)),
                offset: f.offset,
            })
            .collect(),
    }
}

fn ty_out(t: &Type) -> p::Type {
    use p::r#type::Kind;
    let kind = match t {
        Type::Unit => Kind::Unit(p::Unit {}),
        Type::Bool => Kind::Bool(p::Unit {}),
        Type::Bv(width) => Kind::Bv(*width),
        Type::Int => Kind::Int(p::Unit {}),
        Type::Seq(element) => Kind::Seq(Box::new(ty_out(element))),
        Type::Rec(name) => Kind::Rec(name.clone()),
        Type::Ptr => Kind::Ptr(p::Unit {}),
        Type::Mem(bytes) => Kind::Mem(*bytes),
        Type::Ref => Kind::Ref(p::Unit {}),
    };
    p::Type { kind: Some(kind) }
}

fn location_out(l: &Location) -> p::Location {
    p::Location {
        file: l.file.clone(),
        begin_line: l.begin.line,
        begin_column: l.begin.column,
        end_line: l.end.line,
        end_column: l.end.column,
    }
}

fn raise_out(r: &Raise) -> p::Raise {
    p::Raise { kind: r.kind.clone(), payload: Some(ty_out(&r.payload)) }
}

fn variable_out(v: &Variable) -> p::Variable {
    p::Variable {
        name: v.name.clone(),
        r#type: Some(ty_out(&v.ty)),
        source_name: v.source_name.clone().unwrap_or_default(),
        refers: v.refers.as_ref().map(|r| p::Refers {
            r#type: Some(ty_out(&r.ty)),
            what: match r.what {
                Referred::Object => p::Referred::Object,
                Referred::Place => p::Referred::Place,
                Referred::Result => p::Referred::Result,
            }
            .into(),
        }),
    }
}

fn program_out(m: &Program) -> p::Program {
    p::Program {
        instance: m.instance.clone(),
        symbol: m.symbol.clone(),
        view: match m.view {
            View::Safety => p::View::Safety,
            View::Contract => p::View::Contract,
            View::Both => p::View::Both,
        } as i32,
        build_hash: m.build_hash.map(|h| h.to_vec()).unwrap_or_default(),
        params: m.params.iter().map(variable_out).collect(),
        returns: Some(ty_out(&m.returns)),
        raises: m.raises.iter().map(raise_out).collect(),
        locals: m.locals.iter().map(variable_out).collect(),
        blocks: m
            .blocks
            .iter()
            .map(|b| p::Block {
                name: b.name.clone(),
                r#loop: b.loop_id.clone().unwrap_or_default(),
                statements: b.statements.iter().map(statement_out).collect(),
                ending: Some(ending_out(&b.ending)),
            })
            .collect(),
    }
}

fn statement_out(s: &Statement) -> p::Statement {
    use p::statement::Kind;
    let kind = match &s.kind {
        StatementKind::Assign { target, value } => {
            Kind::Assign(p::Assign { target: target.clone(), value: Some(expr_out(value)) })
        }
        StatementKind::Havoc { target } => Kind::Havoc(target.clone()),
        StatementKind::Assert { condition, check } => {
            Kind::Assert(p::Assert { condition: Some(expr_out(condition)), check: check.clone() })
        }
        StatementKind::Assume { condition, reason } => Kind::Assume(p::Assume {
            condition: Some(expr_out(condition)),
            reason: match reason {
                AssumeReason::TypeRange => p::AssumeReason::TypeRange,
                AssumeReason::Abi => p::AssumeReason::Abi,
                AssumeReason::Allocation => p::AssumeReason::Allocation,
            } as i32,
        }),
        StatementKind::Call { target, callee, args, raises_to } => Kind::Call(p::Call {
            target: target.clone().unwrap_or_default(),
            callee: Some(match callee {
                Callee::Direct(name) => p::call::Callee::Direct(name.clone()),
                Callee::Indirect(e) => p::call::Callee::Indirect(expr_out(e)),
            }),
            args: args.iter().map(expr_out).collect(),
            raises_to: raises_to.clone().unwrap_or_default(),
        }),
        StatementKind::Load { target, ty, pointer } => Kind::Load(p::Load {
            target: target.clone(),
            r#type: Some(ty_out(ty)),
            pointer: Some(expr_out(pointer)),
        }),
        StatementKind::Store { ty, pointer, value } => Kind::Store(p::Store {
            r#type: Some(ty_out(ty)),
            pointer: Some(expr_out(pointer)),
            value: Some(expr_out(value)),
        }),
        StatementKind::Alloc { target, size, align, kind } => Kind::Alloc(p::Alloc {
            target: target.clone(),
            size: Some(expr_out(size)),
            align: *align,
            kind: match kind {
                RegionKind::Stack => p::RegionKind::Stack,
                RegionKind::Heap => p::RegionKind::Heap,
                RegionKind::Global => p::RegionKind::Global,
            } as i32,
        }),
        StatementKind::Atomic(a) => Kind::Atomic(p::Atomic {
            target: a.target.clone().unwrap_or_default(),
            action: match a.action {
                Action::Load => p::Action::Load,
                Action::Store => p::Action::Store,
                Action::Exchange => p::Action::Exchange,
                Action::Add => p::Action::Add,
                Action::Or => p::Action::Or,
                Action::CompareExchange => p::Action::CompareExchange,
            } as i32,
            order: order_out(a.order) as i32,
            failure: a.failure.map_or(0, |o| order_out(o) as i32),
            r#type: Some(ty_out(&a.ty)),
            pointer: Some(expr_out(&a.pointer)),
            args: a.args.iter().map(expr_out).collect(),
        }),
        StatementKind::Copy { destination, source, count } => Kind::Copy(p::Copy {
            destination: Some(expr_out(destination)),
            source: Some(expr_out(source)),
            count: Some(expr_out(count)),
        }),
        StatementKind::Fill { destination, byte, count } => Kind::Fill(p::Fill {
            destination: Some(expr_out(destination)),
            byte: Some(expr_out(byte)),
            count: Some(expr_out(count)),
        }),
        StatementKind::Free { pointer } => Kind::Free(expr_out(pointer)),
        StatementKind::Get { target, reference, object, field } => Kind::Get(p::Get {
            target: target.clone(),
            reference: Some(expr_out(reference)),
            object: object.clone(),
            field: field.clone(),
        }),
        StatementKind::Set { reference, object, field, value } => Kind::Set(p::Set {
            reference: Some(expr_out(reference)),
            object: object.clone(),
            field: field.clone(),
            value: Some(expr_out(value)),
        }),
        StatementKind::New { target, object } => {
            Kind::New(p::New { target: target.clone(), object: object.clone() })
        }
        StatementKind::Gap { gap } => Kind::Gap(*gap),
    };
    p::Statement { source: s.source, kind: Some(kind) }
}

fn ending_out(e: &Ending) -> p::Ending {
    use p::ending::Kind;
    let kind = match &e.kind {
        EndingKind::Goto(block) => Kind::Goto(block.clone()),
        EndingKind::If { condition, then, otherwise } => Kind::If(p::If {
            condition: Some(expr_out(condition)),
            then: then.clone(),
            r#else: otherwise.clone(),
        }),
        EndingKind::Switch { value, cases, otherwise } => Kind::Switch(p::Switch {
            value: Some(expr_out(value)),
            cases: cases
                .iter()
                .map(|(value, block)| p::Case { value: value.to_string(), block: block.clone() })
                .collect(),
            r#else: otherwise.clone(),
        }),
        EndingKind::Return(e) => Kind::Return(expr_out(e)),
        EndingKind::Raise { kind, payload } => {
            Kind::Raise(p::RaiseExit { kind: kind.clone(), payload: Some(expr_out(payload)) })
        }
        EndingKind::Unreachable { check } => Kind::Unreachable(check.clone()),
    };
    p::Ending { source: e.source, kind: Some(kind) }
}

fn expr_out(e: &Expr) -> p::Expr {
    let mut m =
        p::Expr { args: e.children().into_iter().map(expr_out).collect(), ..Default::default() };
    let op = match e {
        Expr::Var(name) => {
            m.name = name.clone();
            p::Op::Var
        }
        Expr::Bool(true) => p::Op::True,
        Expr::Bool(false) => p::Op::False,
        Expr::Bv { width, value } => {
            m.index = vec![*width];
            m.value = value.to_string();
            p::Op::Bv
        }
        Expr::Int(value) => {
            m.value = value.to_string();
            p::Op::Int
        }
        Expr::Unit => p::Op::Unit,
        Expr::NullPtr => p::Op::NullPtr,
        Expr::NullRef => p::Op::NullRef,
        Expr::Global(name) => {
            m.name = name.clone();
            p::Op::Global
        }
        Expr::Seq { element, .. } => {
            m.r#type = Some(ty_out(element));
            p::Op::Seq
        }
        Expr::Record { name, fields } => {
            m.name = name.clone();
            m.fields = fields.iter().map(|(field, _)| field.clone()).collect();
            p::Op::Record
        }
        Expr::Field { field, .. } => {
            m.name = field.clone();
            p::Op::Field
        }
        Expr::With { field, .. } => {
            m.name = field.clone();
            p::Op::With
        }
        Expr::RaisedIs(kind) => {
            m.name = kind.clone();
            p::Op::RaisedIs
        }
        Expr::RaisedValue(kind) => {
            m.name = kind.clone();
            p::Op::RaisedValue
        }
        Expr::Op { op, index, .. } => {
            m.index = index.clone();
            op.to_proto()
        }
    };
    m.op = op as i32;
    m
}

fn order(o: p::Order) -> Option<Order> {
    Some(match o {
        p::Order::Unspecified => return None,
        p::Order::Relaxed => Order::Relaxed,
        p::Order::Acquire => Order::Acquire,
        p::Order::Release => Order::Release,
        p::Order::AcqRel => Order::AcquireRelease,
        p::Order::SeqCst => Order::SequentiallyConsistent,
    })
}

fn order_out(o: Order) -> p::Order {
    match o {
        Order::Relaxed => p::Order::Relaxed,
        Order::Acquire => p::Order::Acquire,
        Order::Release => p::Order::Release,
        Order::AcquireRelease => p::Order::AcqRel,
        Order::SequentiallyConsistent => p::Order::SeqCst,
    }
}
