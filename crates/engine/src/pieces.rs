//! Splitting a question that is too hard into smaller ones.
//!
//! A contract can promise one thing in one case and another in the next, all in
//! one expression. To break the promise is to break one part of it, so a solver
//! can also be asked about each part alone.

use std::collections::{HashSet, VecDeque};

use stemma_solver::z3::DeclKind;
use stemma_solver::z3::ast::{Ast, Bool, Dynamic};

/// So many at most. What is left then stays in one piece.
const MOST: usize = 64;

/// Terms that are settled, and others that may still be split, each with whether
/// it has to hold.
type Piece = (Vec<Bool>, Vec<(Bool, bool)>);

/// Questions that each ask for a part: these can all be true at once only if
/// they can in one of the pieces. Only what is denied is split. `None` if that
/// is a single one.
pub fn pieces(all: &[Bool]) -> Option<Vec<Vec<Bool>>> {
    let mut kept = vec![];
    let mut denied = vec![];
    for b in all.iter().flat_map(conjuncts) {
        match under_not(&b) {
            Some(inner) => denied.push((inner, false)),
            None => kept.push(b),
        }
    }
    // The promise comes last, and is split first. Otherwise the conditions for
    // getting there, or those in it, could use up all pieces and leave most of
    // it in one.
    let promise = denied.pop();
    let promised = divide(vec![(kept, promise.into_iter().collect())], true);
    let all = promised.into_iter().map(|(settled, open)| {
        let open = denied.iter().cloned().chain(open).collect();
        (settled, open)
    });
    let done: Vec<_> = divide(all.collect(), false).into_iter().map(|(all, _)| all).collect();
    (done.len() > 1).then_some(done)
}

/// One question for each way of the condition with the most of them. Together
/// they ask for the same. `None` if no condition has several.
pub fn ways(all: &[Bool]) -> Option<Vec<Vec<Bool>>> {
    let all: Vec<Bool> = all.iter().flat_map(conjuncts).collect();
    let ways = |b: &Bool| match (kind(b), parts(b)) {
        (Some(DeclKind::Or), Some(parts)) => parts,
        _ => vec![],
    };
    let most = (0..all.len()).max_by_key(|n| ways(&all[*n]).len())?;
    let each = ways(&all[most]);
    let one = |way: Bool| {
        let mut all = all.clone();
        all[most] = way;
        all
    };
    (each.len() > 1).then(|| each.into_iter().map(one).collect())
}

/// More terms than this are not simplified. In what is nested deeply, a solver
/// can make many times as many out of them.
const SMALL: usize = 500;

/// Whether it is easy to see that this never holds: all of it if it is small,
/// and otherwise one of its small parts.
pub fn is_never(b: &Bool) -> bool {
    let never = |b: &Bool| is_small(b) && b.simplify().as_bool() == Some(false);
    never(b) || conjuncts(b).iter().any(never)
}

pub fn is_small(b: &impl Ast) -> bool {
    let mut seen = HashSet::new();
    let mut waiting = vec![Dynamic::from_ast(b)];
    while let Some(term) = waiting.pop() {
        if seen.len() > SMALL {
            return false;
        }
        if seen.insert(term.clone()) {
            waiting.extend(term.children());
        }
    }
    true
}

/// Splits everything, or only what is denied and leaves the rest open. All take
/// turns, so that no part with many of its own keeps another one whole.
fn divide(pieces: Vec<Piece>, only_denied: bool) -> Vec<Piece> {
    let mut done = vec![];
    let mut waiting = VecDeque::from(pieces);
    while let Some((mut settled, mut open)) = waiting.pop_front() {
        let next = open.iter().rposition(|(_, holds)| !(only_denied && *holds));
        let Some((term, holds)) = next.map(|n| open.remove(n)) else {
            done.push((settled, open));
            continue;
        };
        let ways = match done.len() + waiting.len() < MOST {
            true => split(&term, holds),
            false => None,
        };
        match ways {
            None => {
                settled.push(if holds { term } else { term.not() });
                waiting.push_front((settled, open));
            }
            Some(ways) => waiting.extend(ways.into_iter().map(|way| {
                let open = open.iter().cloned().chain(way).collect();
                (settled.clone(), open)
            })),
        }
    }
    done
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

    /// Conditions with many cases do not keep the promise from being split.
    #[test]
    fn the_promise_is_split_first() {
        let new = |name: &str, n: usize| Bool::new_const(format!("{name}{n}"));
        let case = |n| Bool::and(&[&new("a", n), &new("b", n), &new("c", n)]);
        let path: Vec<Bool> = (0..6).map(|n| case(n).not()).collect();
        let promised: Vec<Bool> = (0..12).map(|n| new("p", n)).collect();
        // The first part of the promise has such conditions itself.
        let long = (0..100)
            .fold(new("q", 0), |rest, n| Bool::and(&[&new("r", n), &new("s", n).implies(rest)]));
        let promise = Bool::and(&[Bool::and(&path).implies(long), Bool::and(&promised)]);
        let asked: Vec<Bool> = path.iter().cloned().chain([promise.not()]).collect();
        let pieces = pieces(&asked).unwrap();
        assert!(pieces.len() < 2 * MOST, "{}", pieces.len());
        for p in &promised {
            assert!(pieces.iter().any(|piece| piece.contains(&p.not())), "{p:?}");
        }
        let any: Vec<Bool> = pieces.iter().map(|p| Bool::and(p)).collect();
        let differ = Bool::or(&any).iff(Bool::and(&asked)).not();
        assert!(matches!(Query::new([&differ]).ask(Limits::default()), Answer::Unsatisfiable));
    }

    /// Together the ways ask for exactly what was asked before.
    #[test]
    fn ways_ask_the_same() {
        let [a, b, c, d] = ["a", "b", "c", "d"].map(Bool::new_const);
        let asked = Bool::and(&[&Bool::or(&[&a, &b]), &Bool::or(&[&b.not(), &c, &d])]);
        let ways = ways(std::slice::from_ref(&asked)).unwrap();
        assert_eq!(ways.len(), 3, "{ways:?}");
        let any: Vec<Bool> = ways.iter().map(|w| Bool::and(w)).collect();
        let differ = Bool::or(&any).iff(&asked).not();
        assert!(matches!(Query::new([&differ]).ask(Limits::default()), Answer::Unsatisfiable));
        // There is only one way for all of these to hold.
        assert!(super::ways(&[Bool::and(&[&a, &b]), c]).is_none());
        assert!(super::ways(&[]).is_none());
    }

    #[test]
    fn what_never_holds_is_seen() {
        let [a, b] = ["a", "b"].map(Bool::new_const);
        let long = (0..SMALL).fold(a.clone(), |rest, n| {
            let new = Bool::new_const(format!("n{n}"));
            Bool::or(&[&new, &rest.not()])
        });
        assert!(!is_small(&long) && is_small(&a));
        let wrong = Bool::and(&[&b, &b.not()]);
        assert!(is_never(&wrong));
        // One small part of something long is enough.
        assert!(is_never(&Bool::and(&[&long, &Bool::or(&[&b, &b.not()]).not()])));
        for possible in [&a, &long, &Bool::or(&[&wrong, &a])] {
            assert!(!is_never(possible), "{possible:?}");
        }
    }
}
