//! Splitting a question that is too hard into smaller ones.
//!
//! A contract can promise one thing in one case and another in the next, all in
//! one expression. To break the promise is to break one part of it, so a solver
//! can also be asked about each part alone.

use stemma_solver::z3::DeclKind;
use stemma_solver::z3::ast::{Ast, Bool, Dynamic};

/// So many at most. What is left then stays in one piece.
const MOST: usize = 64;

/// Questions that each ask for a part: these can all be true at once only if
/// they can in one of the pieces. Only what is denied is split. `None` if that
/// is a single one.
pub fn pieces(all: &[Bool]) -> Option<Vec<Vec<Bool>>> {
    let mut done = vec![];
    let mut kept = vec![];
    let mut denied = vec![];
    for b in all.iter().flat_map(conjuncts) {
        match under_not(&b) {
            Some(inner) => denied.push((inner, false)),
            None => kept.push(b),
        }
    }
    // Each has what is settled, and what may still be split.
    let mut waiting = vec![(kept, denied)];
    while let Some((mut settled, mut open)) = waiting.pop() {
        let Some((term, holds)) = open.pop() else {
            done.push(settled);
            continue;
        };
        let ways = match done.len() + waiting.len() < MOST {
            true => split(&term, holds),
            false => None,
        };
        match ways {
            None => {
                settled.push(if holds { term } else { term.not() });
                waiting.push((settled, open));
            }
            Some(ways) => waiting.extend(ways.into_iter().rev().map(|way| {
                let open = open.iter().cloned().chain(way).collect();
                (settled.clone(), open)
            })),
        }
    }
    (done.len() > 1).then_some(done)
}

fn kind(b: &Bool) -> Option<DeclKind> {
    b.safe_decl().ok().map(|d| d.kind())
}

fn parts(b: &Bool) -> Option<Vec<Bool>> {
    b.children().iter().map(Dynamic::as_bool).collect()
}

fn conjuncts(b: &Bool) -> Vec<Bool> {
    match (kind(b), parts(b)) {
        (Some(DeclKind::And), Some(parts)) => parts.iter().flat_map(conjuncts).collect(),
        _ => vec![b.clone()],
    }
}

fn under_not(b: &Bool) -> Option<Bool> {
    match kind(b) {
        Some(DeclKind::Not) => parts(b)?.pop(),
        _ => None,
    }
}

/// The ways in which a term can hold, or fail to. All of one way have to be so.
type Ways = Vec<Vec<(Bool, bool)>>;

fn split(term: &Bool, holds: bool) -> Option<Ways> {
    let kind = kind(term)?;
    let parts = match kind {
        DeclKind::Not | DeclKind::And | DeclKind::Or | DeclKind::Implies | DeclKind::Ite => {
            parts(term)?
        }
        _ => return None,
    };
    let each = |holds| parts.iter().map(|p| vec![(p.clone(), holds)]).collect();
    let together = |holds| vec![parts.iter().map(|p| (p.clone(), holds)).collect()];
    Some(match (kind, &parts[..], holds) {
        (DeclKind::Not, [inner], _) => vec![vec![(inner.clone(), !holds)]],
        (DeclKind::And, _, true) | (DeclKind::Or, _, false) => together(holds),
        (DeclKind::And, _, false) | (DeclKind::Or, _, true) => each(holds),
        (DeclKind::Implies, [a, b], true) => {
            vec![vec![(a.clone(), false)], vec![(b.clone(), true)]]
        }
        (DeclKind::Implies, [a, b], false) => vec![vec![(a.clone(), true), (b.clone(), false)]],
        (DeclKind::Ite, [when, then, other], _) => vec![
            vec![(when.clone(), true), (then.clone(), holds)],
            vec![(when.clone(), false), (other.clone(), holds)],
        ],
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use stemma_solver::{Answer, Limits, Query};

    /// Together the pieces ask for exactly what was asked before.
    #[test]
    fn pieces_ask_the_same() {
        let [a, b, c, d] = ["a", "b", "c", "d"].map(Bool::new_const);
        let promised = a.ite(&Bool::and(&[&b, &c]), &Bool::or(&[&c.not(), &d.implies(&b)]));
        let asked = Bool::and(&[&d, &promised.not()]);
        let pieces = pieces(std::slice::from_ref(&asked)).unwrap();
        assert_eq!(pieces.len(), 3, "{pieces:?}");
        let any: Vec<Bool> = pieces.iter().map(|p| Bool::and(p)).collect();
        let differ = Bool::or(&any).iff(&asked).not();
        let answer = Query::new([&differ]).ask(Limits::default());
        assert!(matches!(answer, Answer::Unsatisfiable));
        // What is not denied is no promise.
        assert!(super::pieces(&[Bool::or(&[&a, &b])]).is_none());
    }
}
