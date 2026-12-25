//! Three-way merge, item by item. An item conflicts only if both sides changed
//! it. For a chapter, which is a list of items, both may add or remove some.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use uuid::Uuid;

use crate::items::{Body, Chapter, Part, State, Version};

/// Which side wins where both changed an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Ours,
    Theirs,
}

pub type Choices = BTreeMap<Uuid, Side>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Conflict {
    pub item: Uuid,
    /// `None` where it does not exist.
    pub base: Option<Version>,
    pub ours: Option<Version>,
    pub theirs: Option<Version>,
}

/// The merged state, or everything that someone has to decide. There can be
/// several bases if the branches were merged in both directions before. Then
/// all of them have to give the same answer.
pub fn merge(
    bases: &[State],
    ours: &State,
    theirs: &State,
    choices: &Choices,
) -> Result<State, Vec<Conflict>> {
    let nothing = [State::new()];
    let bases = if bases.is_empty() { &nothing } else { bases };
    let ids: BTreeSet<&Uuid> =
        bases.iter().chain([ours, theirs]).flat_map(|state| state.keys()).collect();
    let mut merged = State::new();
    let mut conflicts = vec![];
    for id in ids {
        let (our, their) = (ours.get(id), theirs.get(id));
        let mut results: Vec<Option<Option<Version>>> =
            bases.iter().map(|base| one(base.get(id), our, their)).collect();
        results.dedup();
        let result = match (&results[..], choices.get(id)) {
            ([Some(result)], _) => result.clone(),
            (_, Some(Side::Ours)) => our.cloned(),
            (_, Some(Side::Theirs)) => their.cloned(),
            (_, None) => {
                conflicts.push(Conflict {
                    item: *id,
                    base: bases[0].get(id).cloned(),
                    ours: our.cloned(),
                    theirs: their.cloned(),
                });
                continue;
            }
        };
        if let Some(version) = result {
            merged.insert(*id, version);
        }
    }
    if conflicts.is_empty() { Ok(merged) } else { Err(conflicts) }
}

/// `None` is a conflict, and `Some(None)` an item that is gone.
fn one(
    base: Option<&Version>,
    ours: Option<&Version>,
    theirs: Option<&Version>,
) -> Option<Option<Version>> {
    if ours == theirs || theirs == base {
        return Some(ours.cloned());
    }
    if ours == base {
        return Some(theirs.cloned());
    }
    let chapter = |v: Option<&Version>| match &v?.body {
        Body::Chapter(c) => Some(c.clone()),
        _ => None,
    };
    let (base, ours, theirs) = (chapter(base)?, chapter(ours)?, chapter(theirs)?);
    let name = pick(&base.name, &ours.name, &theirs.name)?.clone();
    let parts = list(&tokens(&base.parts), &tokens(&ours.parts), &tokens(&theirs.parts))?;
    let chapter = Chapter { name, parts: join(parts)? };
    Some(Some(Version::new(Body::Chapter(chapter))))
}

fn pick<'a, T: PartialEq + ?Sized>(base: &'a T, ours: &'a T, theirs: &'a T) -> Option<&'a T> {
    if ours == theirs || theirs == base {
        Some(ours)
    } else if ours == base {
        Some(theirs)
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Prose(Uuid),
    Open,
    Item(String, Uuid),
    Close(String),
}

fn tokens(parts: &[Part]) -> Vec<Token> {
    let mut all = vec![];
    for part in parts {
        match part {
            Part::Prose(id) => all.push(Token::Prose(*id)),
            Part::Formal { items, after } => {
                all.push(Token::Open);
                all.extend(items.iter().map(|(before, id)| Token::Item(before.clone(), *id)));
                all.push(Token::Close(after.clone()));
            }
        }
    }
    all
}

/// Puts the parts back together, if they are still parts, each item once.
fn join(tokens: Vec<Token>) -> Option<Vec<Part>> {
    let mut parts = vec![];
    let mut open: Option<Vec<(String, Uuid)>> = None;
    let mut seen = HashSet::new();
    for token in tokens {
        match (token, &mut open) {
            (Token::Prose(id), None) if seen.insert(id) => parts.push(Part::Prose(id)),
            (Token::Open, None) => open = Some(vec![]),
            (Token::Item(before, id), Some(items)) if seen.insert(id) => {
                // Two that were each the first would stand on one line.
                let before = match items.is_empty() || before.contains('\n') {
                    true => before,
                    false => format!("\n{before}"),
                };
                items.push((before, id));
            }
            (Token::Close(after), Some(items)) => {
                parts.push(Part::Formal { items: std::mem::take(items), after });
                open = None;
            }
            _ => return None,
        }
    }
    open.is_none().then_some(parts)
}

/// Merges two changed lists. Where both only add something at the same place,
/// ours comes first.
fn list(base: &[Token], ours: &[Token], theirs: &[Token]) -> Option<Vec<Token>> {
    let (our_match, their_match) = (matches(base, ours)?, matches(base, theirs)?);
    let mut merged = vec![];
    let (mut b, mut o, mut t) = (0, 0, 0);
    for next in 0..=base.len() {
        let (next_o, next_t) = if next == base.len() {
            (ours.len(), theirs.len())
        } else if let (Some(i), Some(j)) = (our_match[next], their_match[next]) {
            (i, j)
        } else {
            continue;
        };
        let (was, our, their) = (&base[b..next], &ours[o..next_o], &theirs[t..next_t]);
        match pick(was, our, their) {
            Some(chosen) => merged.extend_from_slice(chosen),
            None if was.is_empty() => {
                merged.extend_from_slice(our);
                merged.extend_from_slice(their);
            }
            None => return None,
        }
        merged.extend(base.get(next).cloned());
        (b, o, t) = (next + 1, next_o + 1, next_t + 1);
    }
    Some(merged)
}

/// For each token of `a` its partner in `b`, in a longest common subsequence.
/// `None` if that would take too much memory.
fn matches(a: &[Token], b: &[Token]) -> Option<Vec<Option<usize>>> {
    let width = b.len() + 1;
    let size = (a.len() + 1).checked_mul(width).filter(|n| *n <= 25_000_000)?;
    let mut longest = vec![0u32; size];
    for i in (0..a.len()).rev() {
        for j in (0..b.len()).rev() {
            longest[i * width + j] = match a[i] == b[j] {
                true => longest[(i + 1) * width + j + 1] + 1,
                false => longest[(i + 1) * width + j].max(longest[i * width + j + 1]),
            };
        }
    }
    let mut found = vec![None; a.len()];
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            found[i] = Some(j);
            (i, j) = (i + 1, j + 1);
        } else if longest[(i + 1) * width + j] >= longest[i * width + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::items::{edit, find_chapter, layout, validate};

    const BASE: &str = "one\n\n```stemma\ndefine a = 1\ndefine b = 2\n```\n\ntwo\n\n```stemma\ndefine c = 3\n```\n";

    fn edited(state: &State, text: &str) -> State {
        let mut state = state.clone();
        for (id, version) in edit(&state, "c", Some(text)).unwrap() {
            match version {
                Some(version) => state.insert(id, version),
                None => state.remove(&id),
            };
        }
        state
    }

    fn base() -> State {
        edited(&State::new(), BASE)
    }

    fn text(state: &State) -> String {
        validate(state).unwrap();
        layout(state, find_chapter(state, "c").unwrap().1).unwrap().text
    }

    fn merged(ours: &str, theirs: &str) -> Result<String, Vec<Conflict>> {
        let base = base();
        let (ours, theirs) = (edited(&base, ours), edited(&base, theirs));
        merge(&[base], &ours, &theirs, &Choices::new()).map(|state| text(&state))
    }

    #[test]
    fn different_items_do_not_conflict() {
        let ours = BASE.replace("a = 1", "a = 10").replace("one", "ONE");
        let theirs = BASE.replace("b = 2", "b = 20");
        assert_eq!(merged(&ours, &theirs).unwrap(), ours.replace("b = 2", "b = 20"));
        assert_eq!(merged(&theirs, &ours).unwrap(), ours.replace("b = 2", "b = 20"));
        assert_eq!(merged(&ours, BASE).unwrap(), ours);
        assert_eq!(merged(BASE, &ours).unwrap(), ours);
        assert_eq!(merged(&ours, &ours).unwrap(), ours);
    }

    #[test]
    fn both_can_add_and_remove() {
        let ours = BASE.replace("define c = 3", "define c = 3\ndefine d = 4");
        let theirs = BASE.replace("define c = 3", "define c = 3\ndefine e = 5");
        let both = BASE.replace("define c = 3", "define c = 3\ndefine d = 4\ndefine e = 5");
        assert_eq!(merged(&ours, &theirs).unwrap(), both);
        let removed = BASE.replace("define a = 1\n", "");
        let both = removed.replace("define c = 3", "define c = 3\ndefine e = 5");
        assert_eq!(merged(&removed, &theirs).unwrap(), both);
    }

    #[test]
    fn the_same_item_conflicts() {
        let (ours, theirs) = (BASE.replace("a = 1", "a = 10"), BASE.replace("a = 1", "a = 11"));
        let conflicts = merged(&ours, &theirs).unwrap_err();
        assert_eq!(conflicts.len(), 1);
        let name = |v: &Option<Version>| v.as_ref().unwrap().body.name();
        assert_eq!(name(&conflicts[0].ours), "a");
        // Changed here and deleted there.
        let deleted = BASE.replace("define a = 1\n", "");
        let gone = merged(&ours, &deleted).unwrap_err();
        assert_eq!((gone.len(), &gone[0].theirs), (1, &None));

        let start = base();
        let (ours, theirs) = (edited(&start, &ours), edited(&start, &theirs));
        let bases = std::slice::from_ref(&start);
        let conflicts = merge(bases, &ours, &theirs, &Choices::new()).unwrap_err();
        for (side, wanted) in [(Side::Ours, "a = 10"), (Side::Theirs, "a = 11")] {
            let choices = Choices::from([(conflicts[0].item, side)]);
            let state = merge(bases, &ours, &theirs, &choices).unwrap();
            assert!(text(&state).contains(wanted));
        }
    }

    /// After merges in both directions, neither base alone may decide.
    #[test]
    fn several_bases_have_to_agree() {
        let start = base();
        let (ours, theirs) = (BASE.replace("a = 1", "a = 10"), BASE.replace("a = 1", "a = 11"));
        let (ours, theirs) = (edited(&start, &ours), edited(&start, &theirs));
        let bases = [ours.clone(), theirs.clone()];
        assert_eq!(merge(&bases, &ours, &theirs, &Choices::new()).unwrap_err().len(), 1);
    }
}
