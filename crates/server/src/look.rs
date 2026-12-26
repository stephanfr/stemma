//! What the browser shows: a chapter or some items with everything known about
//! them, for the newest commit or with the user's own drafts.
//!
//! What is not proved or approved is never shown as if it were: the same
//! reports as everywhere else say so, made for exactly the text that is shown.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use serde_json::{Value as Json, json};
use stemma_core::ast::{Package, Symbol, SymbolKind};
use stemma_spec::resolve::Definitions;
use stemma_spec::syntax::Item;
use stemma_spec::{Place, pieces};
use stemma_store::anchor::{Outcome, resolve};
use stemma_store::history::Code as Revisions;
use stemma_store::items::{self, Body, Part, State};
use stemma_store::proofs::{Approval, Approvals};
use stemma_store::{Error, Result, hex};
use stemma_weave::{self as weave, Mark, Tone};
use uuid::Uuid;

use crate::page;
use crate::project::{Project, Unit};
use crate::report::{Code, Report, Spot, code_of};

/// More lines of one function than these are not sent.
const LINES: usize = 400;

/// Which state to look at.
#[derive(Debug, Clone, Default)]
pub struct Look {
    /// With the user's own drafts.
    pub drafts: bool,
    /// Other revisions of the code than the commit names.
    pub code: Revisions,
    /// A chapter with a text that is not even a draft yet.
    pub unsaved: Option<(String, String)>,
}

/// Files by repository, revision and path.
pub type Sources = HashMap<(String, String), BTreeMap<String, String>>;
pub type Files = BTreeMap<(String, String), BTreeSet<String>>;

pub struct View<'a> {
    pub project: &'a Project,
    pub report: &'a Report,
    pub approvals: &'a Approvals,
    /// Without drafts.
    pub committed: &'a State,
    /// Who is looking.
    pub user: Uuid,
}

impl View<'_> {
    /// The code that an item is about.
    fn code(&self, id: Uuid) -> Vec<Code> {
        if let Some(Item::Type(_)) = self.project.formal(id).map(|f| &f.item) {
            let symbols =
                |unit| subjects(self.project, unit, id).into_iter().map(move |s| (unit, s));
            let symbols = self.project.units.iter().flat_map(symbols);
            let mut all: Vec<Code> = vec![];
            for code in symbols.map(|(unit, s)| code_of(&unit.stored, s)) {
                if !all.contains(&code) {
                    all.push(code);
                }
            }
            return all;
        }
        self.report.contracts.get(&id).map_or(vec![], |known| known.code.clone())
    }

    /// The files that `json` wants to show parts of.
    pub fn files(&self, ids: &[Uuid]) -> Files {
        files(ids.iter().flat_map(|id| self.code(*id)))
    }

    pub fn json(&self, chapter: Option<&str>, ids: &[Uuid], sources: &Sources) -> Result<Json> {
        let project = self.project;
        let definitions = Definitions::new(project.formals.iter().map(|f| &f.item));
        let definitions = definitions.map_err(|e| Error::Invalid(e.to_string()))?;
        let state = &project.head.state;
        let block = |id: &Uuid| self.block(*id, &definitions, sources);
        let mut answer = json!({
            "commit": hex(&project.head.commit),
            "code": project.code,
            "warnings": self.report.warnings,
            "chapters": self.chapters(),
            "items": project.formals.iter().map(|f| self.summary(f.id)).collect::<Vec<_>>(),
        });
        if let Some(name) = chapter {
            let missing = || Error::NotFound(format!("there is no chapter {name}"));
            let (_, chapter) = items::find_chapter(state, name).ok_or_else(missing)?;
            let part = |part: &Part| match part {
                Part::Prose(id) => match &state[id].body {
                    Body::Prose(text) => {
                        json!({ "item": id.to_string(), "html": weave::markdown(text) })
                    }
                    _ => Json::Null,
                },
                Part::Formal { items, .. } => {
                    json!({ "blocks": items.iter().map(|(_, id)| block(id)).collect::<Vec<_>>() })
                }
            };
            answer["title"] = page::title(state, chapter).into();
            answer["text"] = items::layout(state, chapter)?.text.into();
            answer["parts"] = chapter.parts.iter().map(part).collect();
        } else if !ids.is_empty() {
            answer["blocks"] = ids.iter().map(block).collect();
        }
        Ok(answer)
    }

    fn chapters(&self) -> Vec<Json> {
        let state = &self.project.head.state;
        let chapter = |(id, c): (Uuid, &items::Chapter)| {
            let mut all = std::iter::once(id).chain(items::members(c));
            let changed = all.any(|id| self.changed(id));
            json!({ "name": c.name, "title": page::title(state, c), "changed": changed })
        };
        items::chapters(state).into_iter().map(chapter).collect()
    }

    fn changed(&self, id: Uuid) -> bool {
        self.project.head.state.get(&id) != self.committed.get(&id)
    }

    /// What an item is called, and how it stands.
    fn summary(&self, id: Uuid) -> Json {
        let formal = self.project.formal(id).expect("only asked about these");
        let verdict = self.report.contracts.get(&id).map(|known| known.verdict.name());
        let is_mine = |a: &Approval| a.item == id && a.approver == self.user;
        let mine = self.approvals.current.iter().any(is_mine);
        let mut own = self.approvals.current.iter().filter(|a| a.item == id).peekable();
        let approval = match own.peek().is_some() {
            true if own.any(|a| !a.own) => "approved",
            true => "own",
            false if self.approvals.lapsed.contains(&id) => "lapsed",
            false => "none",
        };
        json!({
            "item": id.to_string(),
            "kind": self.project.head.state[&id].body.kind(),
            "name": name(&formal.item),
            "chapter": formal.chapter,
            "line": formal.at.line,
            "closure": hex(&self.project.closures[&id].hash),
            "verdict": verdict,
            "approval": match formal.item { Item::Loop(_) => Json::Null, _ => approval.into() },
            "mine": mine,
            "changed": self.changed(id),
        })
    }

    fn block(&self, id: Uuid, definitions: &Definitions, sources: &Sources) -> Json {
        let state = &self.project.head.state;
        if self.project.formal(id).is_none() {
            return json!({ "item": id.to_string(), "gone": true });
        }
        let block = page::block(id, state, self.project, self.report, self.approvals, definitions);
        let mut answer = self.summary(id);
        let inline = |lines: &[String]| lines.iter().map(|l| weave::inline(l)).collect::<Vec<_>>();
        answer["text"] = block.text.into();
        answer["english"] = inline(&block.english).into();
        answer["definitions"] = inline(&block.definitions).into();
        answer["code"] = self.code(id).iter().map(|c| shown(c, sources)).collect();
        answer["samples"] = block
            .samples
            .map_or(Json::Null, |table| json!({ "head": inline(&table.head), "rows": table.rows }));
        answer["marks"] = block.marks.iter().map(mark).collect();
        answer
    }
}

fn files(all: impl Iterator<Item = Code>) -> Files {
    let mut files = Files::new();
    for spot in all.filter_map(|c| c.spot) {
        files.entry((spot.repo, spot.revision)).or_default().insert(spot.file);
    }
    files
}

pub fn name(item: &Item) -> String {
    match item {
        Item::Loop(l) => format!("loop {} of {}", l.number, l.function),
        Item::Type(t) => format!("type {}", t.name),
        other => other.name().to_string(),
    }
}

fn mark(mark: &Mark) -> Json {
    let tone = match mark.tone {
        Tone::Good => "good",
        Tone::Bad => "bad",
        Tone::Doubt => "doubt",
    };
    json!({ "tone": tone, "label": mark.label, "lines": mark.lines })
}

/// Code with its text, if that has been sent.
fn shown(code: &Code, sources: &Sources) -> Json {
    let text = |spot: &Spot| {
        let files = sources.get(&(spot.repo.clone(), spot.revision.clone()))?;
        let (first, last) = (spot.lines.0.max(1) as usize, spot.lines.1 as usize);
        let count = (last + 1).checked_sub(first)?;
        let lines = files.get(&spot.file)?.lines().skip(first - 1);
        let lines: Vec<&str> = lines.take(count.min(LINES)).collect();
        (!lines.is_empty())
            .then(|| json!({ "first": first, "text": lines.join("\n"), "cut": count > LINES }))
    };
    let source = code.spot.as_ref().and_then(text);
    let repo = code.spot.as_ref().map(|s| s.repo.as_str());
    json!({ "signature": code.signature, "place": code.place, "repo": repo, "source": source })
}

/// The symbols of a package that an item is about.
fn subjects<'a>(project: &Project, unit: &'a Unit, id: Uuid) -> Vec<&'a Symbol> {
    let package = unit.package();
    let symbol = |id: &str| package.symbols.iter().find(|s| s.id == id);
    let mut found: Vec<&Symbol> = match project.formal(id).map(|f| &f.item) {
        Some(Item::Contract(_)) => {
            let contracts = unit.set.contracts.iter().filter(|(item, _)| *item == id);
            let of = |instance: &str| {
                let programs = package.programs.iter().map(|p| (&p.instance, &p.symbol));
                let declared = package.declarations.iter().map(|d| (&d.instance, &d.symbol));
                let mut all = programs.chain(declared);
                all.find(|(i, _)| *i == instance).and_then(|(_, s)| symbol(s))
            };
            contracts.filter_map(|(_, c)| of(&c.instance)).collect()
        }
        Some(Item::Loop(_)) => {
            let loops = unit.set.loops.iter().filter(|(item, _)| *item == id);
            loops.filter_map(|(_, l)| symbol(&l.id)).collect()
        }
        Some(Item::Type(_)) => {
            let mut types = unit.set.types.iter().filter(|(item, _, _)| *item == id);
            let name = types.next().map(|(_, name, _)| name);
            let is = |s: &&Symbol| s.kind == SymbolKind::Type && Some(&s.name) == name;
            package.symbols.iter().filter(is).collect()
        }
        Some(Item::Define(_) | Item::Requirement(_)) | None => vec![],
    };
    found.sort_by(|a, b| a.id.cmp(&b.id));
    found.dedup_by(|a, b| a.id == b.id);
    found
}

/// How one item fares when the code moves to another revision.
pub struct Moving {
    item: Uuid,
    outcome: Outcome,
    before: Code,
    after: Option<Code>,
    /// The item with the new name of its function, if that is all it needs.
    renamed: Option<String>,
}

/// The items whose code is not the same in the new revision of a repository.
/// `now` is the branch as it is, and `new` its items with the new code.
pub fn moving(now: &Project, new: &Project, repo: &str) -> Vec<Moving> {
    let mut all: Vec<Moving> = vec![];
    for old in now.units.iter().filter(|u| u.stored.repo == repo) {
        let alike = |u: &&Unit| u.stored.repo == repo && u.stored.language == old.stored.language;
        let config = |u: &Unit| u.package().header.build_config_hash;
        // Build settings change too. Then the only package will do.
        let same = new.units.iter().filter(alike).find(|u| config(u) == config(old));
        let mut others = new.units.iter().filter(alike);
        let only = match (others.next(), others.next()) {
            (Some(one), None) => Some(one),
            _ => None,
        };
        let Some(unit) = same.or(only) else { continue };
        let resolved = resolve(old.package(), unit.package());
        let resolved: HashMap<&str, _> = resolved.iter().map(|r| (r.old.id.as_str(), r)).collect();
        for f in &now.formals {
            for symbol in subjects(now, old, f.id) {
                let Some(r) = resolved.get(symbol.id.as_str()) else { continue };
                if r.outcome == Outcome::Matched {
                    continue;
                }
                let text = new.head.state.get(&f.id).and_then(|v| v.body.formal());
                let one = Moving {
                    item: f.id,
                    outcome: r.outcome,
                    before: code_of(&old.stored, symbol),
                    after: r.new.map(|s| code_of(&unit.stored, s)),
                    renamed: text.zip(r.new).and_then(|(text, s)| {
                        renamed(text, symbol, s, old.package(), unit.package())
                    }),
                };
                // Instances of one template all move alike.
                if !all.iter().any(|o| o.item == one.item && o.before == one.before) {
                    all.push(one);
                }
            }
        }
    }
    all
}

/// The text with another name or number in its first line, checked by reading it.
fn renamed(
    text: &str,
    old: &Symbol,
    new: &Symbol,
    before: &Package,
    after: &Package,
) -> Option<String> {
    let start = Place { line: 1, column: 1 };
    let read =
        |text: &str| pieces(text, start).ok().filter(|p| p.len() == 1).map(|p| p[0].item.clone());
    let item = read(text)?;
    let function = |s: &Symbol, package: &Package| {
        let owner = s.owner.as_ref()?;
        package.symbols.iter().find(|o| o.id == *owner).map(|o| o.name.clone())
    };
    // Counted as in the language of specs: from 1, in the order written.
    let number = |s: &Symbol, package: &Package| {
        let inside = |o: &&Symbol| o.kind == SymbolKind::Loop && o.owner == s.owner;
        let mut all: Vec<&Symbol> = package.symbols.iter().filter(inside).collect();
        all.sort_by_key(|s| (&s.location.file, s.location.begin));
        all.iter().position(|o| o.id == s.id).map(|i| i as u32 + 1)
    };
    let (from, to, wanted) = match &item {
        Item::Contract(c) if c.function == old.name => (
            format!("contract {}", old.name),
            format!("contract {}", new.name),
            (None, new.name.clone()),
        ),
        Item::Type(t) if t.name == old.name => {
            (format!("type {}", old.name), format!("type {}", new.name), (None, new.name.clone()))
        }
        Item::Loop(l) if function(old, before).as_ref() == Some(&l.function) => {
            let (name, number) = (function(new, after)?, number(new, after)?);
            let from = format!("loop {} of {}", l.number, l.function);
            (from, format!("loop {number} of {name}"), (Some(number), name))
        }
        _ => return None,
    };
    if from == to {
        return None;
    }
    // Comments in front of it may use the same words.
    let line = item.at().line as usize - 1;
    let at: usize = text.split_inclusive('\n').take(line).map(str::len).sum();
    let result = format!("{}{}", &text[..at], text[at..].replacen(&from, &to, 1));
    let again = read(&result)?;
    let number = match &again {
        Item::Loop(l) => Some(l.number),
        _ => None,
    };
    ((number, again.name().to_string()) == wanted).then_some(result)
}

pub fn moving_files(all: &[Moving]) -> Files {
    files(all.iter().flat_map(|m| std::iter::once(&m.before).chain(&m.after)).cloned())
}

pub fn moving_json(all: &[Moving], new: &Project, sources: &Sources) -> Json {
    let one = |m: &Moving| {
        let f = new.formal(m.item);
        let version = new.head.state.get(&m.item);
        let problem = new.problems.iter().find(|(id, _)| *id == m.item);
        json!({
            "item": m.item.to_string(),
            "name": f.map(|f| name(&f.item)),
            "chapter": f.map(|f| &f.chapter),
            "text": version.and_then(|v| v.body.formal()),
            "outcome": match m.outcome {
                Outcome::Matched => "matched",
                Outcome::Moved => "moved",
                Outcome::Changed => "changed",
                Outcome::Orphaned => "orphaned",
            },
            "before": shown(&m.before, sources),
            "after": m.after.as_ref().map(|c| shown(c, sources)),
            "renamed": m.renamed,
            // Why the item does not fit the new code as it is now.
            "problem": problem.map(|(_, message)| message),
        })
    };
    all.iter().map(one).collect()
}
