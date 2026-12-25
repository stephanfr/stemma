//! The loops of a program. A valid program has no cycle with two entries, so
//! each belongs to one block that is marked as a loop.

use std::collections::{BTreeSet, HashMap};

use crate::ast::{Block, Program, StatementKind};

/// Where control can go from each block, as indexes.
pub fn successors(program: &Program) -> Vec<Vec<usize>> {
    let index: HashMap<&str, usize> =
        program.blocks.iter().enumerate().map(|(i, b)| (b.name.as_str(), i)).collect();
    let next = |block: &Block| {
        let handlers = block.statements.iter().filter_map(|s| match &s.kind {
            StatementKind::Call { raises_to, .. } => raises_to.as_deref(),
            _ => None,
        });
        handlers.chain(block.ending.kind.targets()).map(|name| index[name]).collect()
    };
    program.blocks.iter().map(next).collect()
}

/// The blocks from which control can return to `head` without leaving its loop,
/// `head` included. `order` has every block before those that it leads to, but
/// for the jumps back.
pub fn loop_body(successors: &[Vec<usize>], order: &[usize], head: usize) -> BTreeSet<usize> {
    let mut place = vec![0; successors.len()];
    order.iter().enumerate().for_each(|(i, block)| place[*block] = i);
    let mut before: Vec<Vec<usize>> = vec![vec![]; successors.len()];
    for (block, next) in successors.iter().enumerate() {
        next.iter().for_each(|n| before[*n].push(block));
    }
    let mut body = BTreeSet::from([head]);
    let mut waiting: Vec<usize> =
        before[head].iter().copied().filter(|b| place[*b] >= place[head]).collect();
    while let Some(block) = waiting.pop() {
        if body.insert(block) {
            waiting.extend(&before[block]);
        }
    }
    body
}

/// The blocks, each after all that lead to it, but for the jumps back.
pub fn in_order(successors: &[Vec<usize>]) -> Vec<usize> {
    let mut order = vec![];
    let mut seen = vec![false; successors.len()];
    seen[0] = true;
    // Depth first, without recursion, since there can be many blocks.
    let mut stack = vec![(0, successors[0].clone())];
    while let Some((block, rest)) = stack.last_mut() {
        match rest.pop() {
            Some(i) if !seen[i] => {
                seen[i] = true;
                stack.push((i, successors[i].clone()));
            }
            Some(_) => {}
            None => {
                order.push(*block);
                stack.pop();
            }
        }
    }
    order.reverse();
    order
}
