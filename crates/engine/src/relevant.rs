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

/// A set of numbers, a bit for each. The last word is not 0, so that equal sets
/// are written the same way.
#[derive(Debug, Default, Clone, PartialEq)]
struct Set(Vec<u64>);

impl Set {
    fn insert(&mut self, n: u32) {
        let (word, bit) = (n as usize / 64, 1 << (n % 64));
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= bit;
    }

    fn contains(&self, n: u32) -> bool {
        self.word(n as usize / 64) & (1 << (n % 64)) != 0
    }

    fn word(&self, n: usize) -> u64 {
        self.0.get(n).copied().unwrap_or(0)
    }

    fn add(&mut self, other: &Set) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }

    fn is_within(&self, other: &Set) -> bool {
        self.0.iter().enumerate().all(|(n, word)| word & !other.word(n) == 0)
    }

    fn meets(&self, other: &Set) -> bool {
        self.0.iter().zip(&other.0).any(|(a, b)| a & b != 0)
    }

    /// Whether one number is in all three.
    fn meets_both(&self, one: &Set, other: &Set) -> bool {
        self.0.iter().zip(&one.0).zip(&other.0).any(|((a, b), c)| a & b & c != 0)
    }

    fn each(&self) -> impl Iterator<Item = u32> {
        let bits = |(n, word): (usize, &u64)| {
            let word = *word;
            (0..64).filter(move |bit| word & (1 << bit) != 0).map(move |bit| n as u32 * 64 + bit)
        };
        self.0.iter().enumerate().flat_map(bits)
    }
}

/// What there is in terms: constants, and functions together with what they are
/// used on, such as a byte at some place. Each has a number.
#[derive(Default)]
pub struct Names {
    numbers: RefCell<HashMap<Dynamic, u32>>,
    known: RefCell<HashMap<Dynamic, Rc<Set>>>,
    /// Those that are a function used on something, such as a byte.
    used: RefCell<Set>,
    /// Those that are true or false.
    truths: RefCell<Set>,
}

impl Names {
    fn of(&self, term: &Bool) -> Rc<Set> {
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
            let inside: Vec<&Rc<Set>> = children.iter().map(|c| &known[c]).collect();
            // Most terms have the same names as one of those in them.
            let all = |one: &&&Rc<Set>| {
                own.is_none_or(|n| one.contains(n)) && inside.iter().all(|s| s.is_within(one))
            };
            let names = match inside.iter().find(all) {
                Some(one) => Rc::clone(one),
                None => {
                    let mut names = Set::default();
                    inside.iter().for_each(|s| names.add(s));
                    own.into_iter().for_each(|n| names.insert(n));
                    names.into()
                }
            };
            known.insert(term, names);
        }
        known[&term].clone()
    }

    /// The truth values with a name that are in these.
    pub fn truths<'a>(&self, all: impl Iterator<Item = &'a Bool>) -> HashSet<Bool> {
        let mut found = Set::default();
        all.for_each(|b| found.add(&self.of(b)));
        let (numbers, truths) = (self.numbers.borrow(), self.truths.borrow());
        let named = numbers.iter().filter(|(_, n)| found.contains(**n) && truths.contains(**n));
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
            !names.meets(&self.used.borrow())
        };
        if !said.all(plain) {
            return None;
        }
        let chosen: Vec<Bool> = facts.iter().filter(|f| plain(f)).cloned().collect();
        (chosen.len() < facts.len()).then_some(chosen)
    }

    /// The facts that are about nothing but what is said.
    pub fn within(&self, facts: &[Bool], said: &Bool) -> Vec<Bool> {
        let said = self.of(said);
        facts.iter().filter(|f| self.of(f).is_within(&said)).cloned().collect()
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
        let mut live = Set::default();
        said.for_each(|b| live.add(&self.of(b)));
        let names: Vec<Rc<Set>> = facts.iter().map(|f| self.of(f)).collect();
        let mut uses: Vec<usize> = vec![0; self.numbers.borrow().len()];
        names.iter().flat_map(|n| n.each()).for_each(|n| uses[n as usize] += 1);
        let mut rare = Set::default();
        (0..).zip(&uses).filter(|(_, n)| **n <= COMMON).for_each(|(n, _)| rare.insert(n));
        let mut chosen = vec![false; facts.len()];
        let (used, truths) = (self.used.borrow(), self.truths.borrow());
        for _ in 0..steps {
            let near = |names: &Rc<Set>| {
                // What says whether a claim holds matters for all its uses.
                let settles = || names.meets_both(&truths, &live) && !names.meets(&used);
                names.is_within(&live) || settles() || names.meets_both(&rare, &live)
            };
            let more: Vec<usize> =
                (0..facts.len()).filter(|i| !chosen[*i] && near(&names[*i])).collect();
            if more.is_empty() {
                break;
            }
            for i in more {
                chosen[i] = true;
                live.add(&names[i]);
            }
        }
        let chosen = facts.iter().zip(chosen).filter(|(_, chosen)| *chosen);
        let chosen: Vec<Bool> = chosen.map(|(fact, _)| fact.clone()).collect();
        (chosen.len() < facts.len()).then_some(chosen)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sets_are_sets() {
        let set = |all: &[u32]| {
            let mut set = Set::default();
            all.iter().for_each(|n| set.insert(*n));
            set
        };
        let (few, many) = (set(&[3, 64]), set(&[200, 3, 64, 3]));
        assert_eq!(many.each().collect::<Vec<_>>(), [3, 64, 200]);
        assert!(many.contains(200) && !many.contains(201) && !few.contains(200));
        assert!(few.is_within(&many) && !many.is_within(&few) && set(&[]).is_within(&few));
        assert!(few.meets(&many) && !few.meets(&set(&[4, 65])));
        assert!(few.meets_both(&many, &set(&[64])) && !few.meets_both(&many, &set(&[200])));
        let mut both = few.clone();
        both.add(&set(&[200]));
        assert_eq!(both, many);
    }

    #[test]
    fn only_facts_about_what_is_said() {
        let [a, b, c] = ["a", "b", "c"].map(Bool::new_const);
        let names = Names::default();
        let facts = [Bool::or(&[&a, &b]), Bool::or(&[&b, &c]), a.not()];
        let found = names.within(&facts, &Bool::and(&[&a, &b]));
        assert_eq!(found, [facts[0].clone(), facts[2].clone()]);
    }
}
