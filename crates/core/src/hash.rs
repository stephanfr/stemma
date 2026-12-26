//! `core_hash`: the identity of a program, whatever its names and locations.

use std::collections::HashMap;
use std::fmt::Write;

use sha2::{Digest, Sha256};

use crate::ast::*;
use crate::print::print_program;
use crate::validate::reverse_postorder;

/// Hashes the canonical form of a program in a valid package.
///
/// The canonical form is the program's text with blocks in reverse postorder,
/// variables and blocks renumbered, and names, locations and explanations
/// taken out. The symbols of its callees and the reasons of its gaps follow.
pub fn core_hash(package: &Package, program: &Program) -> Hash {
    Sha256::digest(canonical(package, program).as_bytes()).into()
}

/// The hash of a file's contents.
pub fn hash_of(bytes: &[u8]) -> Hash {
    Sha256::digest(bytes).into()
}

/// The canonical form as text.
pub fn canonical(package: &Package, program: &Program) -> String {
    let mut names = Names::default();
    let order = reverse_postorder(program);
    for (i, block) in order.iter().enumerate() {
        names.blocks.insert(program.blocks[*block].name.clone(), format!("b{i}"));
    }
    let mut canonical = Program {
        instance: program.instance.clone(),
        symbol: program.symbol.clone(),
        view: program.view,
        build_hash: None,
        params: program.params.iter().map(|v| names.declare(v)).collect(),
        returns: program.returns.clone(),
        raises: program.raises.clone(),
        locals: vec![],
        blocks: order.iter().map(|&b| names.block(&program.blocks[b])).collect(),
    };
    canonical.raises.sort_by(|a, b| a.kind.cmp(&b.kind));
    // Locals in the order of their first use. Unused ones do not matter.
    let types: HashMap<_, _> = program.locals.iter().map(|v| (&v.name, &v.ty)).collect();
    canonical.locals = names
        .locals
        .iter()
        .enumerate()
        .map(|(i, name)| Variable {
            name: format!("v{i}"),
            ty: types[name].clone(),
            source_name: None,
            refers: None,
        })
        .collect();

    let mut text = format!("stemma core hash, format {}\n", package.header.format_version);
    text += &print_program(&canonical);
    for callee in &names.callees {
        let symbol = package
            .programs
            .iter()
            .map(|p| (&p.instance, &p.symbol))
            .chain(package.declarations.iter().map(|d| (&d.instance, &d.symbol)))
            .find(|(instance, _)| *instance == callee)
            .map(|(_, symbol)| symbol);
        writeln!(text, "callee {callee:?} {symbol:?}").unwrap();
    }
    for gap in &names.gaps {
        writeln!(text, "gap {:?}", package.gaps[*gap as usize - 1].reason).unwrap();
    }
    text
}

/// The entries of the source map that a program refers to, in the order of its
/// canonical form. Programs with the same `core_hash` have the same number, so a
/// place in one of them can be found in the other.
pub fn sources(program: &Program) -> Vec<u32> {
    let blocks = reverse_postorder(program).into_iter().map(|b| &program.blocks[b]);
    blocks.flat_map(|b| b.statements.iter().map(|s| s.source).chain([b.ending.source])).collect()
}

#[derive(Default)]
struct Names {
    blocks: HashMap<String, String>,
    variables: HashMap<String, String>,
    locals: Vec<String>,
    callees: Vec<String>,
    gaps: Vec<u32>,
}

impl Names {
    fn declare(&mut self, param: &Variable) -> Variable {
        let name = format!("p{}", self.variables.len());
        self.variables.insert(param.name.clone(), name.clone());
        Variable { name, ty: param.ty.clone(), source_name: None, refers: param.refers.clone() }
    }

    fn variable(&mut self, name: &mut String) {
        if let Some(new) = self.variables.get(name) {
            *name = new.clone();
            return;
        }
        let new = format!("v{}", self.locals.len());
        self.locals.push(name.clone());
        self.variables.insert(std::mem::replace(name, new.clone()), new);
    }

    fn block(&mut self, block: &Block) -> Block {
        let mut result = block.clone();
        result.name = self.blocks[&block.name].clone();
        for statement in &mut result.statements {
            statement.source = 0;
            self.statement(&mut statement.kind);
        }
        result.ending.source = 0;
        match &mut result.ending.kind {
            EndingKind::Goto(target) => self.target(target),
            EndingKind::If { condition, then, otherwise } => {
                self.expr(condition);
                self.target(then);
                self.target(otherwise);
            }
            EndingKind::Switch { value, cases, otherwise } => {
                self.expr(value);
                cases.iter_mut().for_each(|(_, target)| self.target(target));
                self.target(otherwise);
            }
            EndingKind::Return(e) | EndingKind::Raise { payload: e, .. } => self.expr(e),
            EndingKind::Unreachable { .. } => {}
        }
        result
    }

    fn target(&self, block: &mut String) {
        *block = self.blocks[block].clone();
    }

    fn statement(&mut self, statement: &mut StatementKind) {
        match statement {
            StatementKind::Havoc { target } | StatementKind::New { target, .. } => {
                self.variable(target);
            }
            StatementKind::Assign { target, value: e }
            | StatementKind::Load { target, pointer: e, .. }
            | StatementKind::Alloc { target, size: e, .. }
            | StatementKind::Get { target, reference: e, .. } => {
                self.expr(e);
                self.variable(target);
            }
            StatementKind::Assert { condition: e, .. }
            | StatementKind::Assume { condition: e, .. }
            | StatementKind::Free { pointer: e } => self.expr(e),
            StatementKind::Store { pointer: a, value: b, .. }
            | StatementKind::Set { reference: a, value: b, .. } => {
                self.expr(a);
                self.expr(b);
            }
            StatementKind::Atomic(a) => {
                self.expr(&mut a.pointer);
                a.args.iter_mut().for_each(|e| self.expr(e));
                a.target.iter_mut().for_each(|t| self.variable(t));
            }
            StatementKind::Copy { destination: a, source: b, count: c }
            | StatementKind::Fill { destination: a, byte: b, count: c } => {
                self.expr(a);
                self.expr(b);
                self.expr(c);
            }
            StatementKind::Call { target, callee, args, raises_to } => {
                match callee {
                    Callee::Direct(name) if !self.callees.contains(name) => {
                        self.callees.push(name.clone());
                    }
                    Callee::Direct(_) => {}
                    Callee::Indirect(e) => self.expr(e),
                }
                args.iter_mut().for_each(|e| self.expr(e));
                if let Some(target) = target {
                    self.variable(target);
                }
                if let Some(block) = raises_to {
                    self.target(block);
                }
            }
            StatementKind::Gap { gap } => {
                self.gaps.push(*gap);
                *gap = self.gaps.len() as u32;
            }
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        match e {
            Expr::Var(name) => self.variable(name),
            Expr::Bool(_)
            | Expr::Bv { .. }
            | Expr::Int(_)
            | Expr::Unit
            | Expr::NullPtr
            | Expr::NullRef
            | Expr::Global(_)
            | Expr::RaisedIs(_)
            | Expr::RaisedValue(_) => {}
            Expr::Seq { items: args, .. } | Expr::Op { args, .. } => {
                args.iter_mut().for_each(|e| self.expr(e));
            }
            Expr::Record { fields, .. } => fields.iter_mut().for_each(|(_, e)| self.expr(e)),
            Expr::Field { record, .. } => self.expr(record),
            Expr::With { record, value, .. } => {
                self.expr(record);
                self.expr(value);
            }
        }
    }
}
