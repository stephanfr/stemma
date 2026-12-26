//! What is versioned: chapters, and the prose, definitions and contracts in
//! them. Each is an item with an identity of its own, so that two people can
//! work on one chapter, and an approval stays with its contract.

use std::collections::{BTreeMap, HashMap, HashSet};

use serde_json::{Value as Json, json};
use stemma_spec::resolve::Definitions;
use stemma_spec::syntax::Item;
use stemma_spec::{Place, chapter, english, pieces};
use uuid::Uuid;

use crate::{Error, Hash, Result, check_name, hash_of, invalid};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Body {
    Chapter(Chapter),
    /// Markdown.
    Prose(String),
    /// In the spec language, with the comments in front of it.
    Definition(String),
    Contract(String),
    /// What stays true in a loop.
    Loop(String),
    /// What always holds for the objects of a type.
    Type(String),
    /// What another document asks for.
    Requirement(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Chapter {
    pub name: String,
    pub parts: Vec<Part>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Part {
    Prose(Uuid),
    Formal {
        /// Each with the blank space in front of it.
        items: Vec<(String, Uuid)>,
        after: String,
    },
}

/// One state of one item.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Version {
    pub hash: Hash,
    pub body: Body,
}

/// All items at one commit.
pub type State = BTreeMap<Uuid, Version>;

impl Body {
    pub fn kind(&self) -> &'static str {
        match self {
            Body::Chapter(_) => "chapter",
            Body::Prose(_) => "prose",
            Body::Definition(_) => "definition",
            Body::Contract(_) => "contract",
            Body::Loop(_) => "loop_invariant",
            Body::Type(_) => "type_invariant",
            Body::Requirement(_) => "requirement",
        }
    }

    /// The text of a formal item.
    pub fn formal(&self) -> Option<&str> {
        match self {
            Body::Definition(text)
            | Body::Contract(text)
            | Body::Loop(text)
            | Body::Type(text)
            | Body::Requirement(text) => Some(text),
            Body::Chapter(_) | Body::Prose(_) => None,
        }
    }

    /// Canonical: objects have their keys in alphabetical order.
    pub fn json(&self) -> String {
        let value = match self {
            Body::Prose(text)
            | Body::Definition(text)
            | Body::Contract(text)
            | Body::Loop(text)
            | Body::Type(text)
            | Body::Requirement(text) => json!({ "text": text }),
            Body::Chapter(c) => {
                let parts: Vec<Json> = c.parts.iter().map(part_json).collect();
                json!({ "name": c.name, "parts": parts })
            }
        };
        value.to_string()
    }

    pub fn parse(kind: &str, json: &str) -> Result<Body> {
        let broken = || Error::Invalid(format!("the stored {kind} cannot be read"));
        let value: Json = serde_json::from_str(json).map_err(|_| broken())?;
        let text = |key: &str| value[key].as_str().map(String::from).ok_or_else(broken);
        Ok(match kind {
            "prose" => Body::Prose(text("text")?),
            "definition" => Body::Definition(text("text")?),
            "contract" => Body::Contract(text("text")?),
            "loop_invariant" => Body::Loop(text("text")?),
            "type_invariant" => Body::Type(text("text")?),
            "requirement" => Body::Requirement(text("text")?),
            "chapter" => {
                let parts = value["parts"].as_array().ok_or_else(broken)?;
                let parts = parts.iter().map(|p| part(p).ok_or_else(broken));
                Body::Chapter(Chapter { name: text("name")?, parts: parts.collect::<Result<_>>()? })
            }
            _ => return Err(broken()),
        })
    }

    /// What a person would call it.
    pub fn name(&self) -> String {
        let first_line = |text: &str| {
            let line = text.lines().find(|l| !l.trim().is_empty()).unwrap_or("").trim();
            match line.char_indices().nth(60) {
                Some((end, _)) => format!("{}…", &line[..end]),
                None => line.to_string(),
            }
        };
        match self {
            Body::Chapter(c) => c.name.clone(),
            Body::Prose(text) => first_line(text),
            Body::Definition(text)
            | Body::Contract(text)
            | Body::Loop(text)
            | Body::Type(text)
            | Body::Requirement(text) => match formal(text, START) {
                Ok(item) => item.name().to_string(),
                Err(_) => first_line(text),
            },
        }
    }
}

fn part_json(part: &Part) -> Json {
    match part {
        Part::Prose(id) => json!({ "prose": id.to_string() }),
        Part::Formal { items, after } => {
            let items: Vec<Json> =
                items.iter().map(|(before, id)| json!([before, id.to_string()])).collect();
            json!({ "after": after, "items": items })
        }
    }
}

fn part(value: &Json) -> Option<Part> {
    let id = |v: &Json| Uuid::parse_str(v.as_str()?).ok();
    if let Some(prose) = value.get("prose") {
        return Some(Part::Prose(id(prose)?));
    }
    let items = value["items"].as_array()?.iter();
    let items = items.map(|i| Some((i[0].as_str()?.to_string(), id(&i[1])?)));
    Some(Part::Formal {
        items: items.collect::<Option<_>>()?,
        after: value["after"].as_str()?.into(),
    })
}

impl Version {
    pub fn new(body: Body) -> Version {
        Version { hash: hash_of(&[body.kind().as_bytes(), body.json().as_bytes()]), body }
    }
}

const START: Place = Place { line: 1, column: 1 };

/// Reads the text of one definition or contract.
fn formal(text: &str, at: Place) -> Result<Item> {
    let mut all = pieces(text, at).map_err(|e| Error::Invalid(e.to_string()))?;
    match (all.pop(), all.is_empty()) {
        (Some(one), true) => Ok(one.item),
        _ => invalid("this has to be one definition or contract"),
    }
}

pub fn find_chapter<'a>(state: &'a State, name: &str) -> Option<(Uuid, &'a Chapter)> {
    chapters(state).into_iter().find(|(_, c)| c.name == name)
}

/// By name.
pub fn chapters(state: &State) -> Vec<(Uuid, &Chapter)> {
    let all = state.iter().filter_map(|(id, v)| match &v.body {
        Body::Chapter(c) => Some((*id, c)),
        _ => None,
    });
    let mut all: Vec<_> = all.collect();
    all.sort_by(|a, b| a.1.name.cmp(&b.1.name));
    all
}

/// A chapter as one text, and where each formal item starts in it.
#[derive(Debug, Clone, Default)]
pub struct Layout {
    pub text: String,
    pub places: Vec<(Uuid, Place)>,
}

pub fn layout(state: &State, chapter: &Chapter) -> Result<Layout> {
    let missing = |id: &Uuid| {
        Error::Invalid(format!("the chapter {} refers to {id}, which is gone", chapter.name))
    };
    let mut all = Layout::default();
    let mut was_formal = false;
    for part in &chapter.parts {
        if !all.text.is_empty() && !all.text.ends_with('\n') {
            all.text.push('\n');
        }
        match part {
            Part::Prose(id) => {
                let Some(Version { body: Body::Prose(text), .. }) = state.get(id) else {
                    return Err(missing(id));
                };
                all.text += text;
                was_formal = false;
            }
            Part::Formal { items, after } => {
                if was_formal {
                    all.text.push('\n');
                }
                all.text += "```stemma\n";
                for (before, id) in items {
                    let Some(text) = state.get(id).and_then(|v| v.body.formal()) else {
                        return Err(missing(id));
                    };
                    all.text += before;
                    let line_start = all.text.rfind('\n').map_or(0, |i| i + 1);
                    let line = all.text.matches('\n').count() as u32 + 1;
                    let column = all.text[line_start..].chars().count() as u32 + 1;
                    all.places.push((*id, Place { line, column }));
                    all.text += text;
                }
                all.text += after;
                if !all.text.ends_with('\n') {
                    all.text.push('\n');
                }
                all.text += "```\n";
                was_formal = true;
            }
        }
    }
    Ok(all)
}

/// What tells formal items apart: a contract may be about an overloaded function.
fn key(item: &Item) -> String {
    match item {
        Item::Define(d) => format!("define {}", d.name),
        Item::Contract(c) => {
            let types: Vec<_> = c.params.iter().map(|p| p.ty.as_str()).collect();
            format!("contract {}({})", c.function, types.join(", "))
        }
        Item::Loop(l) => {
            let types: Vec<_> = l.params.iter().map(|p| p.ty.as_str()).collect();
            format!("loop {} of {}({})", l.number, l.function, types.join(", "))
        }
        Item::Type(t) => format!("type {}", t.name),
        Item::Requirement(r) => format!("requirement {}", r.name),
    }
}

/// The changes that give a chapter this text, or remove it. Items keep their
/// identity where one can tell: a definition or contract by its name, and prose
/// by its text, or else by what stands in front of it.
pub fn edit(state: &State, name: &str, text: Option<&str>) -> Result<Vec<(Uuid, Option<Version>)>> {
    check_name("chapter", name)?;
    let old = find_chapter(state, name);
    let Some(text) = text else {
        let Some((id, chapter)) = old else {
            return Err(Error::NotFound(format!("there is no chapter {name}")));
        };
        return Ok(std::iter::once(id).chain(members(chapter)).map(|id| (id, None)).collect());
    };

    // What there was: formal items by key, and prose with what stood before it.
    let mut formals: Vec<(Uuid, String, String)> = vec![];
    let mut proses: Vec<(Uuid, &str, Option<Uuid>)> = vec![];
    let mut before = None;
    for id in old.iter().flat_map(|(_, c)| members(c)) {
        match &state.get(&id).ok_or_else(|| Error::Invalid(format!("{id} is gone")))?.body {
            Body::Prose(text) => proses.push((id, text, before)),
            Body::Definition(text)
            | Body::Contract(text)
            | Body::Loop(text)
            | Body::Type(text)
            | Body::Requirement(text) => {
                let item = formal(text, START)?;
                formals.push((id, key(&item), item.name().into()));
            }
            Body::Chapter(_) => {}
        }
        before = Some(id);
    }

    let read = |e: stemma_spec::Error| Error::Invalid(e.to_string());
    let new = chapter::read(text).map_err(read)?;
    let mut result: Vec<(Uuid, Option<Version>)> = vec![];
    let mut parts: Vec<Part> = vec![];
    // Exact matches come first, for the whole chapter, then weaker ones.
    let mut same: HashMap<String, Uuid> = HashMap::new();
    let mut split = vec![];
    for part in &new {
        if let chapter::Part::Formal { at, text, .. } = part {
            let all = pieces(text, *at).map_err(read)?;
            for piece in &all {
                let key = key(&piece.item);
                if !same.contains_key(&key)
                    && let Some(i) = formals.iter().position(|(_, k, _)| *k == key)
                {
                    same.insert(key, formals.remove(i).0);
                }
            }
            split.push(all);
        }
        // Two equal paragraphs are two items.
        if let chapter::Part::Prose { text, .. } = part
            && !same.contains_key(&format!("prose {text}"))
            && let Some(i) = proses.iter().position(|(_, t, _)| t == text)
        {
            same.insert(format!("prose {text}"), proses.remove(i).0);
        }
    }
    let mut split = split.into_iter();
    let mut previous = None;
    for part in &new {
        match part {
            chapter::Part::Prose { text, .. } => {
                let id = same.remove(&format!("prose {text}")).unwrap_or_else(|| {
                    match proses.iter().position(|(_, _, before)| *before == previous) {
                        Some(i) => proses.remove(i).0,
                        None => Uuid::new_v4(),
                    }
                });
                previous = Some(id);
                parts.push(Part::Prose(id));
                result.push((id, Some(Version::new(Body::Prose(text.clone())))));
            }
            chapter::Part::Formal { text, .. } => {
                let mut items = vec![];
                let mut used = 0;
                for piece in split.next().expect("one for each") {
                    let id = same.remove(&key(&piece.item)).unwrap_or_else(|| {
                        let kind = |k: &str| k.split(' ').next().map(String::from);
                        let alike = |(_, k, name): &(Uuid, String, String)| {
                            name == piece.item.name() && kind(k) == kind(&key(&piece.item))
                        };
                        match formals.iter().position(alike) {
                            Some(i) => formals.remove(i).0,
                            None => Uuid::new_v4(),
                        }
                    });
                    let body = match &piece.item {
                        Item::Define(_) => Body::Definition(piece.text.into()),
                        Item::Contract(_) => Body::Contract(piece.text.into()),
                        Item::Loop(_) => Body::Loop(piece.text.into()),
                        Item::Type(_) => Body::Type(piece.text.into()),
                        Item::Requirement(_) => Body::Requirement(piece.text.into()),
                    };
                    used += piece.before.len() + piece.text.len();
                    items.push((piece.before.into(), id));
                    previous = Some(id);
                    result.push((id, Some(Version::new(body))));
                }
                parts.push(Part::Formal { items, after: text[used..].into() });
            }
        }
    }
    let gone = formals.iter().map(|f| f.0).chain(proses.iter().map(|p| p.0));
    result.extend(gone.map(|id| (id, None)));
    let id = old.map_or_else(Uuid::new_v4, |(id, _)| id);
    result.push((id, Some(Version::new(Body::Chapter(Chapter { name: name.into(), parts })))));
    result.retain(|(id, new)| state.get(id) != new.as_ref());
    Ok(result)
}

/// The change that gives one formal item another text. It stays the same item,
/// even under another name. Its kind cannot change.
pub fn edit_one(state: &State, item: Uuid, text: &str) -> Result<(Uuid, Option<Version>)> {
    let Some(old) = state.get(&item) else {
        return Err(Error::NotFound(format!("there is no item {item}")));
    };
    let text = text.trim().to_string();
    let new = match (&old.body, formal(&text, START)?) {
        (Body::Definition(_), Item::Define(_)) => Body::Definition(text),
        (Body::Contract(_), Item::Contract(_)) => Body::Contract(text),
        (Body::Loop(_), Item::Loop(_)) => Body::Loop(text),
        (Body::Type(_), Item::Type(_)) => Body::Type(text),
        (Body::Requirement(_), Item::Requirement(_)) => Body::Requirement(text),
        _ => return invalid("the new text is not the same kind of item"),
    };
    Ok((item, Some(Version::new(new))))
}

/// The items of a chapter in order.
pub fn members(chapter: &Chapter) -> Vec<Uuid> {
    let members = chapter.parts.iter().flat_map(|part| match part {
        Part::Prose(id) => vec![*id],
        Part::Formal { items, .. } => items.iter().map(|(_, id)| *id).collect(),
    });
    members.collect()
}

/// A definition or contract, and where it stands.
#[derive(Debug, Clone)]
pub struct Formal {
    pub id: Uuid,
    pub item: Item,
    pub chapter: String,
    /// In the text of the chapter.
    pub at: Place,
}

/// All definitions, contracts, rules of types and claims about loops, by chapter
/// and place.
pub fn formals(state: &State) -> Result<Vec<Formal>> {
    let mut all = vec![];
    for (_, chapter) in chapters(state) {
        for (id, at) in layout(state, chapter)?.places {
            let text = state[&id].body.formal().expect("only these have places");
            let item = formal(text, at);
            let item = item.map_err(|e| Error::Invalid(format!("{}:{e}", chapter.name)))?;
            all.push(Formal { id, item, chapter: chapter.name.clone(), at });
        }
    }
    Ok(all)
}

/// A formal item with everything its meaning depends on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Closure {
    /// Changes with the meaning of any part, and not with comments or layout.
    pub hash: Hash,
    /// The definitions it reaches. For a requirement also the contracts that
    /// it names, since they give it its meaning here.
    pub definitions: Vec<Uuid>,
}

pub fn closures(formals: &[Formal]) -> Result<HashMap<Uuid, Closure>> {
    let definitions = Definitions::new(formals.iter().map(|f| &f.item));
    let definitions = definitions.map_err(|e| Error::Invalid(e.to_string()))?;
    let ids: HashMap<&str, &Formal> = formals
        .iter()
        .filter(|f| matches!(f.item, Item::Define(_)))
        .map(|f| (f.item.name(), f))
        .collect();
    let one = |f: &Formal| {
        let mut parts = vec![english::canonical(&f.item)];
        let mut reached = vec![];
        let named = |other: &&Formal| match (&f.item, &other.item) {
            (Item::Requirement(r), Item::Contract(c)) => r.names(&c.function),
            _ => false,
        };
        let contracts: Vec<&Formal> = formals.iter().filter(named).collect();
        let defines = std::iter::once(f).chain(contracts.iter().copied());
        let defines = defines.flat_map(|one| definitions.reached(&one.item));
        let mut texts = vec![];
        for used in defines.map(|d| ids[d.name.as_str()]).chain(contracts.iter().copied()) {
            if !reached.contains(&used.id) {
                texts
                    .push((matches!(used.item, Item::Contract(_)), english::canonical(&used.item)));
                reached.push(used.id);
            }
        }
        // Where the contracts stand does not matter. Definitions alone are in
        // the order of their names already, and approvals rely on it.
        if !contracts.is_empty() {
            texts.sort();
        }
        parts.extend(texts.into_iter().map(|(_, text)| text));
        let parts: Vec<&[u8]> = parts.iter().map(|p| p.as_bytes()).collect();
        (f.id, Closure { hash: hash_of(&parts), definitions: reached })
    };
    Ok(formals.iter().map(one).collect())
}

/// Whether the items fit together. What only the code can tell, such as whether
/// a function exists, is not looked at.
pub fn validate(state: &State) -> Result<()> {
    let mut names = HashSet::new();
    let mut placed = HashSet::new();
    for (_, chapter) in chapters(state) {
        check_name("chapter", &chapter.name)?;
        if !names.insert(&chapter.name) {
            return invalid(format!("there are two chapters {}", chapter.name));
        }
        for id in members(chapter) {
            if !placed.insert(id) {
                return invalid(format!("the chapter {} holds an item twice", chapter.name));
            }
        }
        // The parts could fit together in another way than they were written.
        let text = layout(state, chapter)?.text;
        let again = chapter::read(&text)
            .map_err(|e| Error::Invalid(format!("{}:{e}", chapter.name)))?
            .iter()
            .map(|p| match p {
                chapter::Part::Formal { items, .. } => items.len(),
                chapter::Part::Prose { .. } => 0,
            })
            .sum::<usize>();
        let formal = |p: &Part| match p {
            Part::Formal { items, .. } => items.len(),
            Part::Prose(_) => 0,
        };
        if again != chapter.parts.iter().map(formal).sum::<usize>() {
            return invalid(format!("the parts of the chapter {} do not fit", chapter.name));
        }
    }
    for (id, version) in state {
        if !matches!(version.body, Body::Chapter(_)) && !placed.contains(id) {
            let (kind, name) = (version.body.kind(), version.body.name());
            return invalid(format!("the {kind} {name:?} is in no chapter"));
        }
    }
    let mut keys: HashMap<String, String> = HashMap::new();
    for f in formals(state)? {
        let place = format!("{}:{}", f.chapter, f.at.line);
        if let Some(first) = keys.insert(key(&f.item), place.clone()) {
            return invalid(format!("{place}: `{}` is in {first} already", f.item.name()));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = include_str!("../tests/common/chapter.md");

    fn apply(state: &mut State, changes: Vec<(Uuid, Option<Version>)>) {
        for (id, version) in changes {
            match version {
                Some(version) => state.insert(id, version),
                None => state.remove(&id),
            };
        }
    }

    fn state(text: &str) -> State {
        let mut state = State::new();
        let changes = edit(&state, "c", Some(text)).unwrap();
        apply(&mut state, changes);
        validate(&state).unwrap();
        state
    }

    fn text(state: &State) -> String {
        layout(state, find_chapter(state, "c").unwrap().1).unwrap().text
    }

    fn named(state: &State, name: &str) -> Uuid {
        *state.iter().find(|(_, v)| v.body.name() == name).unwrap().0
    }

    #[test]
    fn a_chapter_comes_back_as_written() {
        let state = state(TEXT);
        assert_eq!(text(&state), TEXT);
        assert!(edit(&state, "c", Some(TEXT)).unwrap().is_empty());
        for f in formals(&state).unwrap() {
            let line = TEXT.lines().nth(f.item.at().line as usize - 1).unwrap();
            assert!(line.contains(f.item.name()), "{line}");
        }
        for version in state.values() {
            assert_eq!(
                Body::parse(version.body.kind(), &version.body.json()).unwrap(),
                version.body
            );
        }
    }

    #[test]
    fn json_is_canonical() {
        let chapter = Chapter { name: "n".into(), parts: vec![Part::Prose(Uuid::nil())] };
        assert_eq!(
            Body::Chapter(chapter).json(),
            r#"{"name":"n","parts":[{"prose":"00000000-0000-0000-0000-000000000000"}]}"#
        );
    }

    #[test]
    fn an_edit_changes_only_what_it_touches() {
        let mut state = state(TEXT);
        let distance = named(&state, "distance");
        let changed = TEXT.replace("uint32(b - a)", "uint32(a - b)");
        let changes = edit(&state, "c", Some(&changed)).unwrap();
        assert_eq!(changes.iter().map(|c| c.0).collect::<Vec<_>>(), [distance]);
        // Prose in the place of the old one is the same item.
        let changed = TEXT.replace("The line between the two", "The border between them");
        let changes = edit(&state, "c", Some(&changed)).unwrap();
        assert_eq!(changes.len(), 1);
        assert!(state.contains_key(&changes[0].0));
        // Deleting everything leaves nothing behind.
        let changes = edit(&state, "c", None).unwrap();
        apply(&mut state, changes);
        assert!(state.is_empty());
    }

    #[test]
    fn equal_paragraphs_are_different_items() {
        let block = "```stemma\ndefine a = 1\n```\n";
        let twice = format!("same\n{block}same\n");
        let state = state(&twice);
        assert_eq!(state.len(), 4);
        assert!(edit(&state, "c", Some(&twice)).unwrap().is_empty());
        let changes = edit(&state, "c", Some(&format!("{twice}{block}").replace("= 1", "= 2")));
        assert!(changes.unwrap().iter().all(|(_, new)| new.is_some()));
    }

    #[test]
    fn a_closure_follows_the_meaning() {
        let hashes = |text: &str| {
            let formals = formals(&state(text)).unwrap();
            let closures = closures(&formals).unwrap();
            let mut all: Vec<_> =
                formals.iter().map(|f| (f.item.name().to_string(), closures[&f.id].hash)).collect();
            all.sort();
            all
        };
        let one = "```stemma\ndefine a = 1\ndefine b = a\ndefine c = 3\n```\n";
        assert_eq!(
            hashes(one),
            hashes(&one.replace("define b = a", "\n# why\ndefine b  =  a # so"))
        );
        let (old, new) = (hashes(one), hashes(&one.replace("a = 1", "a = 2")));
        let changed: Vec<_> =
            old.iter().zip(&new).filter(|(x, y)| x != y).map(|(x, _)| x.0.as_str()).collect();
        assert_eq!(changed, ["a", "b"]);
    }

    #[test]
    fn a_requirement_depends_on_its_contracts() {
        let text = "```stemma\ndefine a = 1\ncontract f(n: uint32) returns a\ncontract g(n: uint32) \
                    returns 1\nrequirement \"R\" says \"x\" met by f\n```\n";
        let hash = |text: &str, name: &str| {
            let state = state(text);
            closures(&formals(&state).unwrap()).unwrap()[&named(&state, name)].clone()
        };
        let old = hash(text, "R");
        assert_eq!(old.definitions.len(), 2, "the contract and what it uses");
        for (from, to, moves) in [
            ("a = 1", "a = 2", true),
            ("returns a", "returns a + 1", true),
            ("returns 1", "returns 2", false),
        ] {
            assert_eq!(hash(&text.replace(from, to), "R").hash != old.hash, moves, "{to}");
        }
        // The contract does not know about it.
        let other = text.replace("says \"x\"", "says \"y\"");
        assert_eq!(hash(text, "f").hash, hash(&other, "f").hash);
        assert_ne!(old.hash, hash(&other, "R").hash);
        let twice = format!("{text}\n```stemma\nrequirement \"R\" says \"z\" met by g\n```\n");
        let mut state = State::new();
        let changes = edit(&state, "c", Some(&twice)).unwrap();
        apply(&mut state, changes);
        assert!(validate(&state).unwrap_err().to_string().contains("already"));
    }

    #[test]
    fn items_that_do_not_fit_are_refused() {
        let twice = "```stemma\ndefine a = 1\ndefine a = 2\n```\n";
        let mut state = State::new();
        let changes = edit(&state, "c", Some(twice)).unwrap();
        apply(&mut state, changes);
        assert!(validate(&state).unwrap_err().to_string().contains("already"));

        let mut state = self::state("one\n");
        state.insert(Uuid::new_v4(), Version::new(Body::Prose("lost".into())));
        assert!(validate(&state).unwrap_err().to_string().contains("in no chapter"));
    }
}
