//! A chapter for reading.

use serde_json::Value as Json;
use stemma_spec::english;
use stemma_spec::resolve::Definitions;
use stemma_spec::syntax::Item;
use stemma_store::items::{Body, Chapter, Part, State, find_chapter};
use stemma_store::proofs::Approvals;
use stemma_store::{Error, Result, hex};
use stemma_weave::{self as weave, Block, Mark, Page, Table, Tone};
use uuid::Uuid;

use crate::project::Project;
use crate::report::{ItemReport, Report, Verdict};

pub fn page(
    workspace: &str,
    branch: &str,
    name: &str,
    project: &Project,
    report: &Report,
    approvals: &Approvals,
) -> Result<String> {
    let state = &project.head.state;
    let (_, chapter) = find_chapter(state, name)
        .ok_or_else(|| Error::NotFound(format!("there is no chapter {name} on {branch}")))?;
    let definitions = Definitions::new(project.formals.iter().map(|f| &f.item));
    let definitions = definitions.map_err(|e| Error::Invalid(e.to_string()))?;
    let mut about = vec![
        ("Workspace".into(), workspace.into()),
        ("Branch".into(), branch.into()),
        ("Commit".into(), hex(&project.head.commit)[..12].into()),
    ];
    for (repo, revision) in &project.code {
        about.push((repo.clone(), revision[..12].into()));
    }
    let mut parts = vec![];
    for part in &chapter.parts {
        parts.push(match part {
            Part::Prose(id) => match &state[id].body {
                Body::Prose(text) => weave::Part::Prose(text.clone()),
                _ => continue,
            },
            Part::Formal { items, .. } => {
                let blocks = items
                    .iter()
                    .map(|(_, id)| block(*id, state, project, report, approvals, &definitions));
                weave::Part::Formal(blocks.collect())
            }
        });
    }
    let page =
        Page { title: title(state, chapter), about, warnings: report.warnings.clone(), parts };
    Ok(weave::html(&page))
}

/// The first heading, or else the name.
pub fn title(state: &State, chapter: &Chapter) -> String {
    let prose = chapter.parts.iter().find_map(|part| match part {
        Part::Prose(id) => match &state[id].body {
            Body::Prose(text) => Some(text),
            _ => None,
        },
        Part::Formal { .. } => None,
    });
    let heading = prose.and_then(|text| text.lines().find_map(|l| l.strip_prefix("# ")));
    heading.unwrap_or(&chapter.name).trim().into()
}

pub fn block(
    id: Uuid,
    state: &State,
    project: &Project,
    report: &Report,
    approvals: &Approvals,
    definitions: &Definitions,
) -> Block {
    let mut block = Block { id: id.to_string(), ..Block::default() };
    if let Some(text) = state[&id].body.formal() {
        block.text = text.into();
    }
    let Some(formal) = project.formal(id) else { return block };
    match &formal.item {
        Item::Define(d) => block.english = vec![english::definition(d, definitions)],
        Item::Contract(c) => {
            let used = definitions.reached(&formal.item);
            let text = english::contract(c, &used, definitions);
            (block.english, block.definitions) = (text.contract, text.definitions);
        }
        Item::Loop(l) => {
            let used = definitions.reached(&formal.item);
            let text = english::a_loop(l, &used, definitions);
            (block.english, block.definitions) = (text.contract, text.definitions);
        }
        Item::Type(t) => {
            let used = definitions.reached(&formal.item);
            let text = english::a_type(t, &used, definitions);
            (block.english, block.definitions) = (text.contract, text.definitions);
        }
        Item::Requirement(r) => {
            block.english = english::requirement(r).contract;
            let used = project.closures[&id].definitions.iter().filter_map(|i| project.formal(*i));
            for used in used {
                if let Item::Contract(c) = &used.item {
                    let text = english::contract(c, &[], definitions);
                    let lines = text.contract.join(" ");
                    block.definitions.push(format!("`{}`: {lines}", c.function));
                }
            }
        }
    }
    let is_requirement = matches!(formal.item, Item::Requirement(_));
    if let Some(known) = report.contracts.get(&id) {
        let code = known.code.iter();
        block.code = code.map(|c| (c.signature.clone(), c.place.clone())).collect();
        block.samples = samples(known);
        block.marks.push(verdict(known, is_requirement));
    }
    // What is claimed about a loop is only a step of a proof.
    if !matches!(formal.item, Item::Loop(_)) {
        block.marks.push(approval(id, approvals));
    }
    block
}

fn verdict(known: &ItemReport, is_requirement: bool) -> Mark {
    let (tone, label) = match known.verdict {
        Verdict::Proved if is_requirement => (Tone::Good, "Proved, as far as the contracts say it"),
        Verdict::Assumed if is_requirement => (Tone::Doubt, "Assumed in part, not proved"),
        Verdict::Missing => (Tone::Doubt, "Not proved: a contract is missing"),
        Verdict::Unmet => (Tone::Doubt, "Not met, on purpose"),
        Verdict::Proved => (Tone::Good, "Proved: the code does what the contract says"),
        Verdict::Refuted => (Tone::Bad, "Refuted: the code does something else"),
        Verdict::Faulty => (Tone::Bad, "The contract itself is wrong"),
        Verdict::Assumed => (Tone::Doubt, "Assumed, not proved"),
        Verdict::Open => (Tone::Doubt, "Not proved: it rests on something that is not"),
        Verdict::Unknown => (Tone::Doubt, "Not proved: the solver gave no answer"),
        Verdict::Unsupported => (Tone::Doubt, "Not proved: the code uses something unsupported"),
        Verdict::Waiting => (Tone::Doubt, "Not proved yet: the proof is waiting for a worker"),
        Verdict::Unchecked => (Tone::Doubt, "Not proved: nobody has asked for the proof"),
    };
    Mark { tone, label: label.into(), lines: known.lines.clone() }
}

fn approval(id: Uuid, approvals: &Approvals) -> Mark {
    let own: Vec<_> = approvals.current.iter().filter(|a| a.item == id).collect();
    let mut lines: Vec<String> = own
        .iter()
        .map(|a| {
            let remark = if a.own { ", who also wrote a part of it" } else { "" };
            format!("by {} on {} UTC{remark}", a.by, a.at)
        })
        .collect();
    if approvals.reworded.contains(&id) {
        lines.push("The text beside it has changed since. Does it still say the same?".into());
    }
    let (tone, label) = if own.iter().any(|a| !a.own) {
        (Tone::Good, "Approved")
    } else if !own.is_empty() {
        (Tone::Doubt, "Approved only by an author")
    } else if approvals.lapsed.contains(&id) {
        (Tone::Doubt, "The approval has lapsed: it, or something it uses, has changed")
    } else {
        (Tone::Doubt, "Not approved")
    };
    Mark { tone, label: label.into(), lines }
}

fn samples(known: &ItemReport) -> Option<Table> {
    let rows = known.samples.as_array()?;
    let mut head: Vec<String> = known.params.iter().map(|p| format!("`{p}`")).collect();
    head.push("result".into());
    let row = |sample: &Json| {
        // The place for a result has no column.
        let inputs = sample["inputs"].as_array()?.iter().filter(|v| !v.is_null());
        let mut cells: Vec<Option<String>> = inputs.map(|v| v.as_str().map(String::from)).collect();
        let value = sample["value"].as_str().unwrap_or("?");
        cells.push(match sample["outcome"].as_str()? {
            "returns" => Some(value.into()),
            "raises" => Some(format!("raises {value}")),
            _ => None,
        });
        Some(cells)
    };
    Some(Table { head, rows: rows.iter().filter_map(row).collect() })
}
