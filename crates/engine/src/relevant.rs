//! Which of the facts that are always true have to do with a question. What is
//! left out can only keep something from being proved, so a proof without it
//! counts, and any other answer has to be asked for again with all of them.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use stemma_solver::z3::DeclKind;
use stemma_solver::z3::ast::{Ast, Bool, Dynamic};

/// Fewer facts than this are not worth sorting out.
pub const MANY: usize = 1000;
/// A name in so many facts, such as that of a parameter, says nothing about
/// which of them belong together.
const COMMON: usize = 64;

/// What there is in terms: constants, and functions together with what they are
/// used on, such as a byte at some place. Each has a number.
#[derive(Default)]
pub struct Names {
    numbers: RefCell<HashMap<Dynamic, u32>>,
    known: RefCell<HashMap<Dynamic, Rc<[u32]>>>,
    /// Those that are a function used on something, such as a byte.
    used: RefCell<HashSet<u32>>,
    /// Those that are true or false.
    truths: RefCell<HashSet<u32>>,
}

impl Names {
    fn of(&self, term: &Bool) -> Rc<[u32]> {
        let term = Dynamic::from_ast(term);
        let mut known = self.known.borrow_mut();
        // Terms are nested too deeply for a function that calls itself.
        let mut waiting = vec![(term.clone(), false)];
        while let Some((term, ready)) = waiting.pop() {
            if known.contains_key(&term) {
                continue;
            }
            let children = term.children();
            if !ready {
                waiting.push((term, true));
                waiting.extend(children.into_iter().map(|c| (c, false)));
                continue;
            }
            let own = term.safe_decl().ok().filter(|d| d.kind() == DeclKind::Uninterpreted);
            let own = own.map(|_| {
                let mut numbers = self.numbers.borrow_mut();
                let next = numbers.len() as u32;
                let number = *numbers.entry(term.clone()).or_insert(next);
                if !children.is_empty() {
                    self.used.borrow_mut().insert(number);
                } else if term.as_bool().is_some() {
                    self.truths.borrow_mut().insert(number);
                }
                number
            });
            let inside: Vec<Rc<[u32]>> = children.iter().map(|c| known[c].clone()).collect();
            // Most terms have the same names as the longest one in them.
            let longest = inside.iter().max_by_key(|names| names.len()).cloned();
            let longest = longest.unwrap_or_else(|| Rc::from([]));
            let others = inside.iter().flat_map(|names| names.iter()).chain(&own);
            let mut more: Vec<u32> =
                others.filter(|n| longest.binary_search(n).is_err()).copied().collect();
            let names = if more.is_empty() {
                longest
            } else {
                more.extend(longest.iter());
                more.sort_unstable();
                more.dedup();
                more.into()
            };
            known.insert(term, names);
        }
        known[&term].clone()
    }

    /// The truth values with a name that are in these.
    pub fn truths<'a>(&self, all: impl Iterator<Item = &'a Bool>) -> HashSet<Bool> {
        let mut found: HashSet<u32> = HashSet::new();
        for b in all {
            let names = self.of(b);
            let truths = self.truths.borrow();
            found.extend(names.iter().filter(|n| truths.contains(n)));
        }
        let numbers = self.numbers.borrow();
        let named = numbers.iter().filter(|(_, n)| found.contains(n));
        named.filter_map(|(term, _)| term.as_bool()).collect()
    }

    /// The facts that are only about numbers with a name, not about what is in
    /// memory. None if what is said is about more, or if that leaves nothing out.
    pub fn plain<'a>(
        &self,
        facts: &[Bool],
        mut said: impl Iterator<Item = &'a Bool>,
    ) -> Option<Vec<Bool>> {
        let plain = |b: &Bool| {
            let names = self.of(b);
            let used = self.used.borrow();
            !names.iter().any(|n| used.contains(n))
        };
        if !said.all(plain) {
            return None;
        }
        let chosen: Vec<Bool> = facts.iter().filter(|f| plain(f)).cloned().collect();
        (chosen.len() < facts.len()).then_some(chosen)
    }

    /// The facts that have to do with what is said, by so many steps from one
    /// to the next. None if that leaves nothing out.
    pub fn choose<'a>(
        &self,
        facts: &[Bool],
        said: impl Iterator<Item = &'a Bool>,
        steps: usize,
    ) -> Option<Vec<Bool>> {
        if facts.len() < MANY {
            return None;
        }
        let mut live: HashSet<u32> = HashSet::new();
        said.for_each(|b| live.extend(self.of(b).iter()));
        let names: Vec<Rc<[u32]>> = facts.iter().map(|f| self.of(f)).collect();
        let mut uses: HashMap<u32, usize> = HashMap::new();
        names.iter().flat_map(|n| n.iter()).for_each(|n| *uses.entry(*n).or_default() += 1);
        let mut chosen = vec![false; facts.len()];
        let (used, truths) = (self.used.borrow(), self.truths.borrow());
        for _ in 0..steps {
            let near = |names: &Rc<[u32]>| {
                // What says whether a claim holds matters for all its uses.
                let settles = || {
                    names.iter().any(|n| truths.contains(n) && live.contains(n))
                        && !names.iter().any(|n| used.contains(n))
                };
                names.iter().all(|n| live.contains(n))
                    || settles()
                    || names.iter().any(|n| uses[n] <= COMMON && live.contains(n))
            };
            let more: Vec<usize> =
                (0..facts.len()).filter(|i| !chosen[*i] && near(&names[*i])).collect();
            if more.is_empty() {
                break;
            }
            for i in more {
                chosen[i] = true;
                live.extend(names[i].iter());
            }
        }
        let chosen = facts.iter().zip(chosen).filter(|(_, chosen)| *chosen);
        let chosen: Vec<Bool> = chosen.map(|(fact, _)| fact.clone()).collect();
        (chosen.len() < facts.len()).then_some(chosen)
    }
}
