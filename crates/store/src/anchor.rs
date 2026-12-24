//! Finds the code that an anchor means after the code has changed.
//!
//! An anchor is a symbol of one package. Only [`Outcome::Matched`] may be used
//! without asking anyone, so whenever there is doubt the outcome is another one.

use std::collections::{HashMap, HashSet};

use stemma_core::ast::{Package, Symbol, SymbolKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Outcome {
    /// The same symbol, with the same tokens.
    Matched,
    /// The same tokens under another ID. Someone has to confirm it.
    Moved,
    /// Probably the same thing, but its tokens differ.
    Changed,
    /// Nothing in the new code fits.
    Orphaned,
}

#[derive(Debug, Clone, Copy)]
pub struct Resolved<'a> {
    pub old: &'a Symbol,
    pub outcome: Outcome,
    /// The symbol found, unless the anchor is orphaned.
    pub new: Option<&'a Symbol>,
}

/// Looks up every symbol of `old` in `new`, in the order of `old`.
pub fn resolve<'a>(old: &'a Package, new: &'a Package) -> Vec<Resolved<'a>> {
    let (old_index, new_index) = (Index::new(old), Index::new(new));
    let mut done: HashMap<&str, Resolved> = HashMap::new();
    // Owners come first, since loops and fields are looked up inside them.
    let owned = |s: &&Symbol| s.owner.is_some();
    let (inner, outer): (Vec<&Symbol>, Vec<&Symbol>) = old.symbols.iter().partition(owned);
    for symbol in outer {
        done.insert(&symbol.id, top_level(symbol, &old_index, &new_index));
    }
    for symbol in inner {
        let owner = symbol.owner.as_deref().and_then(|id| done.get(id)).copied();
        let resolved = owner.map_or(orphaned(symbol), |owner| {
            owner.new.map_or(orphaned(symbol), |new_owner| {
                inside(symbol, owner.outcome, new_owner, &old_index, &new_index)
            })
        });
        done.insert(&symbol.id, resolved);
    }
    old.symbols.iter().map(|s| done[s.id.as_str()]).collect()
}

struct Index<'a> {
    by_id: HashMap<&'a str, &'a Symbol>,
    by_hash: HashMap<(SymbolKind, [u8; 32]), Vec<&'a Symbol>>,
    by_name: HashMap<(SymbolKind, &'a str), Vec<&'a Symbol>>,
    by_owner: HashMap<&'a str, Vec<&'a Symbol>>,
}

impl<'a> Index<'a> {
    fn new(package: &'a Package) -> Self {
        let mut index = Index {
            by_id: HashMap::new(),
            by_hash: HashMap::new(),
            by_name: HashMap::new(),
            by_owner: HashMap::new(),
        };
        for s in &package.symbols {
            index.by_id.insert(&s.id, s);
            index.by_hash.entry((s.kind, s.source_hash)).or_default().push(s);
            index.by_name.entry((s.kind, &s.name)).or_default().push(s);
            if let Some(owner) = &s.owner {
                index.by_owner.entry(owner).or_default().push(s);
            }
        }
        index
    }

    /// The symbols of the same kind and tokens inside one owner.
    fn twins(&self, owner: &str, of: &Symbol) -> Vec<&'a Symbol> {
        let all = self.by_owner.get(owner).into_iter().flatten();
        all.filter(|s| s.kind == of.kind && s.source_hash == of.source_hash).copied().collect()
    }
}

fn orphaned(old: &Symbol) -> Resolved<'_> {
    Resolved { old, outcome: Outcome::Orphaned, new: None }
}

fn found<'a>(old: &'a Symbol, outcome: Outcome, new: &'a Symbol) -> Resolved<'a> {
    Resolved { old, outcome, new: Some(new) }
}

/// The only symbol in both lists of candidates that the other version lacks.
fn only<'a>(old: Option<&Vec<&Symbol>>, new: Option<&Vec<&'a Symbol>>) -> Option<&'a Symbol> {
    match (old.map(|v| &v[..]), new.map(|v| &v[..])) {
        (Some([_]), Some([one])) => Some(one),
        _ => None,
    }
}

fn top_level<'a>(symbol: &'a Symbol, old: &Index<'a>, new: &Index<'a>) -> Resolved<'a> {
    if let Some(same) = new.by_id.get(symbol.id.as_str()).filter(|s| s.kind == symbol.kind) {
        let equal = same.source_hash == symbol.source_hash;
        return found(symbol, if equal { Outcome::Matched } else { Outcome::Changed }, same);
    }
    // One that was there before is itself, not this one under a new name.
    let is_new = |s: &&Symbol| !old.by_id.contains_key(s.id.as_str());
    let hash = (symbol.kind, symbol.source_hash);
    if let Some(one) = only(old.by_hash.get(&hash), new.by_hash.get(&hash)).filter(is_new) {
        return found(symbol, Outcome::Moved, one);
    }
    let name = (symbol.kind, symbol.name.as_str());
    if let Some(one) = only(old.by_name.get(&name), new.by_name.get(&name)).filter(is_new) {
        return found(symbol, Outcome::Changed, one);
    }
    orphaned(symbol)
}

/// A loop or a field, whose owner is now `new_owner`.
fn inside<'a>(
    symbol: &'a Symbol,
    owner_outcome: Outcome,
    new_owner: &'a Symbol,
    old: &Index<'a>,
    new: &Index<'a>,
) -> Resolved<'a> {
    let old_owner = symbol.owner.as_deref().unwrap_or_default();
    // An ID starts with the owner's, so the rest is its place inside.
    let place = symbol.id.strip_prefix(old_owner).unwrap_or(&symbol.id);
    let same_place = new.by_id.get(format!("{}{place}", new_owner.id).as_str()).copied();
    let same_place = same_place.filter(|s| s.kind == symbol.kind);

    if owner_outcome == Outcome::Matched
        && let Some(same) = same_place.filter(|s| s.source_hash == symbol.source_hash)
    {
        return found(symbol, Outcome::Matched, same);
    }
    // Two loops can have the same tokens. Then the place does not tell them
    // apart either, since a loop may have been added in front.
    let (twins, new_twins) = (old.twins(old_owner, symbol), new.twins(&new_owner.id, symbol));
    if let ([_], [one]) = (&twins[..], &new_twins[..]) {
        let stayed = owner_outcome != Outcome::Moved && one.id == symbol.id;
        return found(symbol, if stayed { Outcome::Matched } else { Outcome::Moved }, one);
    }
    // What is there now, unless it is known to be another one that moved here.
    let others: HashSet<_> = old.by_owner[old_owner]
        .iter()
        .filter(|s| s.id != symbol.id)
        .map(|s| (s.kind, s.source_hash))
        .collect();
    match same_place.filter(|s| !others.contains(&(s.kind, s.source_hash))) {
        Some(there) => found(symbol, Outcome::Changed, there),
        None => match new_twins[..] {
            [] => orphaned(symbol),
            [first, ..] => found(symbol, Outcome::Changed, first),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stemma_core::ast::{Location, Position};

    /// Each symbol is `kind id tokens`, and `>` puts one inside the last
    /// function or type.
    fn package(symbols: &[(&str, &str)]) -> Package {
        let mut package =
            stemma_core::read_text(include_str!("../../../tests/core/sample.core")).unwrap();
        package.symbols.clear();
        let mut outer = String::new();
        for (id, tokens) in symbols {
            let (kind, owner, id) = match id.strip_prefix('>') {
                Some(rest) => (SymbolKind::Loop, Some(outer.clone()), format!("{outer}{rest}")),
                None => (SymbolKind::Function, None, id.to_string()),
            };
            if owner.is_none() {
                outer = id.clone();
            }
            let mut source_hash = [0; 32];
            source_hash[..tokens.len()].copy_from_slice(tokens.as_bytes());
            let start = Position { line: 1, column: 1 };
            package.symbols.push(Symbol {
                // The part before `#` stands for the name, the rest for the types.
                name: id.split('#').next().unwrap().into(),
                id,
                kind,
                signature: String::new(),
                location: Location { file: "a".into(), begin: start, end: start },
                source_hash,
                owner,
            });
        }
        package
    }

    fn check(old: &[(&str, &str)], new: &[(&str, &str)], wanted: &[(Outcome, &str)]) {
        let (old, new) = (package(old), package(new));
        let got: Vec<_> = resolve(&old, &new)
            .iter()
            .map(|r| (r.outcome, r.new.map_or("", |s| s.id.as_str()).to_string()))
            .collect();
        let wanted: Vec<_> = wanted.iter().map(|(o, id)| (*o, id.to_string())).collect();
        assert_eq!(got, wanted);
    }

    use Outcome::*;

    #[test]
    fn functions() {
        check(&[("f", "x")], &[("g", "y"), ("f", "x")], &[(Matched, "f")]);
        check(&[("f", "x")], &[("f", "y")], &[(Changed, "f")]);
        check(&[("f", "x")], &[("n::f", "x")], &[(Moved, "n::f")]);
        check(&[("f#int", "x")], &[("f#long", "y")], &[(Changed, "f#long")]);
        check(&[("f", "x")], &[("g", "y")], &[(Orphaned, "")]);
    }

    #[test]
    fn doubt_is_not_a_move() {
        // Two candidates, and two that could each claim the one candidate.
        check(&[("f", "x")], &[("g", "x"), ("h", "x")], &[(Orphaned, "")]);
        check(&[("f", "x"), ("g", "x")], &[("h", "x")], &[(Orphaned, ""), (Orphaned, "")]);
        // `g` was there all along.
        check(&[("f", "x"), ("g", "y")], &[("g", "x")], &[(Orphaned, ""), (Changed, "g")]);
        // Overloads: which of them it became is unknown.
        check(&[("f#int", "x")], &[("f#long", "y"), ("f#char", "z")], &[(Orphaned, "")]);
    }

    #[test]
    fn loops_in_a_changed_function() {
        let old = &[("f", "1"), (">/0", "a"), (">/1", "b")];
        check(
            old,
            &[("f", "2"), (">/0", "a"), (">/1", "b")],
            &[(Changed, "f"), (Matched, "f/0"), (Matched, "f/1")],
        );
        // A new first loop pushes the others back.
        check(
            old,
            &[("f", "2"), (">/0", "c"), (">/1", "a"), (">/2", "b")],
            &[(Changed, "f"), (Moved, "f/1"), (Moved, "f/2")],
        );
        // The first loop is gone. What is in its place is the second.
        check(old, &[("f", "2"), (">/0", "b")], &[(Changed, "f"), (Orphaned, ""), (Moved, "f/0")]);
        check(
            old,
            &[("f", "2"), (">/0", "c"), (">/1", "b")],
            &[(Changed, "f"), (Changed, "f/0"), (Matched, "f/1")],
        );
    }

    #[test]
    fn equal_loops_are_never_matched_by_place_alone() {
        let old = &[("f", "1"), (">/0", "a")];
        // Another copy in front: `f/0` has the right tokens but may be the new one.
        let copied = &[("f", "2"), (">/0", "a"), (">/1", "a")];
        check(old, copied, &[(Changed, "f"), (Changed, "f/0")]);
        // Nothing in the function changed, so its equal loops are who they were.
        check(copied, copied, &[(Matched, "f"), (Matched, "f/0"), (Matched, "f/1")]);
    }

    #[test]
    fn loops_follow_their_function() {
        let old = &[("f", "1"), (">/0", "a")];
        check(old, &[("n::f", "1"), (">/0", "a")], &[(Moved, "n::f"), (Moved, "n::f/0")]);
        check(old, &[("g", "2"), (">/0", "a")], &[(Orphaned, ""), (Orphaned, "")]);
    }
}
