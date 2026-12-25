//! Proves that a changed copy of a program does the same as the original, for
//! all inputs with which the original never goes a way that was removed.
//!
//! No solver is needed. The two are followed side by side, and each step of the
//! original has to be the same step in the copy. That also covers pointers and
//! loops, about which `diff` says nothing.

use std::collections::{HashMap, HashSet};

use stemma_core::ast::*;

/// What is supposed to be different.
#[derive(Debug, Clone, Default)]
pub struct Changes {
    /// By block: the value that its condition never has.
    pub never: HashMap<String, bool>,
    /// By block and number of the statement: what is called instead. That it is
    /// a proven copy of what was called before is for the caller to know.
    pub calls: HashMap<(String, usize), String>,
}

/// An error says where they differ.
pub fn same(original: &Program, copy: &Program, changes: &Changes) -> Result<(), String> {
    let types = |all: &[Variable]| all.iter().map(|v| (v.name.clone(), v.ty.clone())).collect();
    let (a, b): (Vec<_>, Vec<_>) = (types(&original.params), types(&copy.params));
    if a != b || original.returns != copy.returns || original.raises != copy.raises {
        return Err("they have different parameters or results".into());
    }
    let locals: HashMap<_, _> = types(&original.locals).into_iter().collect();
    if let Some(v) = copy.locals.iter().find(|v| locals.get(&v.name) != Some(&v.ty)) {
        return Err(format!("the original has no such variable {}", v.name));
    }
    let blocks = |p: &'_ Program| -> HashMap<String, usize> {
        p.blocks.iter().enumerate().map(|(i, b)| (b.name.clone(), i)).collect()
    };
    let (originals, copies) = (blocks(original), blocks(copy));

    let mut seen = HashSet::new();
    let (mut never, mut calls) = (0, 0);
    let mut waiting = vec![(0, 0)];
    while let Some((a, b)) = waiting.pop() {
        if !seen.insert((a, b)) {
            continue;
        }
        let (a, block) = (&original.blocks[a], b);
        let b = &copy.blocks[block];
        let differs = |what: &str| Err(format!("{what} in block {} differs", a.name));
        if a.name != b.name || a.loop_id != b.loop_id {
            return differs("the name or the loop");
        }
        let mut there = b.statements.iter().enumerate().peekable();
        for (n, s) in a.statements.iter().enumerate() {
            let mut wanted = s.kind.clone();
            if let Some(instead) = changes.calls.get(&(a.name.clone(), n)) {
                let StatementKind::Call { callee: Callee::Direct(name), .. } = &mut wanted else {
                    return differs("a statement that is not a call");
                };
                *name = instead.clone();
                calls += 1;
            }
            let next = there.peek().map_or(b.statements.len(), |(i, _)| *i);
            if there.next_if(|(_, s)| s.kind == wanted).is_some() {
                continue;
            }
            // A value for a way that is gone.
            if let StatementKind::Assign { target, .. } = &wanted
                && !is_read(copy, &copies, (block, next), target)
            {
                continue;
            }
            return differs(&format!("statement {n}"));
        }
        if there.next().is_some() {
            return differs("the number of statements");
        }
        match (&a.ending.kind, &b.ending.kind, changes.never.get(&a.name)) {
            (EndingKind::If { then, otherwise, .. }, EndingKind::Goto(next), Some(gone)) => {
                never += 1;
                let left = if *gone { otherwise } else { then };
                if left != next {
                    return differs("the way that is left");
                }
            }
            (_, _, Some(_)) => return differs("a branch that should be gone"),
            (x, y, None) if x == y => {}
            _ => return differs("the ending"),
        }
        let handlers = b.statements.iter().filter_map(|s| match &s.kind {
            StatementKind::Call { raises_to, .. } => raises_to.as_deref(),
            _ => None,
        });
        for next in handlers.chain(b.ending.kind.targets()) {
            waiting.push((originals[next], copies[next]));
        }
    }
    // Something is wrong if a change cannot be found. A block that a removed
    // way leads to is no longer there, and needs no change.
    let there = |block: &String| copies.contains_key(block);
    let wanted = changes.never.keys().filter(|b| there(b)).count();
    if never != wanted || calls != changes.calls.keys().filter(|(b, _)| there(b)).count() {
        return Err("a change was not made".into());
    }
    Ok(())
}

/// Whether some run reads a variable, from a statement on, before it gets
/// another value.
fn is_read(
    program: &Program,
    index: &HashMap<String, usize>,
    from: (usize, usize),
    variable: &str,
) -> bool {
    let reads = |e: &Expr| {
        let mut waiting = vec![e];
        while let Some(e) = waiting.pop() {
            if matches!(e, Expr::Var(name) if name == variable) {
                return true;
            }
            waiting.extend(e.children());
        }
        false
    };
    let mut seen = HashSet::new();
    let mut waiting = vec![from];
    while let Some((block, start)) = waiting.pop() {
        let block = &program.blocks[block];
        let mut next = vec![];
        let mut ends = false;
        for s in &block.statements[start..] {
            if s.kind.exprs().into_iter().any(reads) {
                return true;
            }
            if let StatementKind::Call { raises_to: Some(handler), .. } = &s.kind {
                next.push(handler.as_str());
            }
            if s.kind.target() == Some(variable) {
                ends = true;
                break;
            }
        }
        if !ends {
            if block.ending.kind.expr().into_iter().any(reads) {
                return true;
            }
            next.extend(block.ending.kind.targets());
        }
        for name in next {
            if seen.insert(name.to_string()) {
                waiting.push((index[name], 0));
            }
        }
    }
    false
}
