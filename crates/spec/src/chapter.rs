//! A chapter: Markdown, with formal blocks fenced as `stemma`.

use crate::syntax::Item;
use crate::{Place, Result, error, parse};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Part {
    Prose { at: Place, text: String },
    Formal { at: Place, text: String, items: Vec<Item> },
}

/// Splits a chapter into its parts and reads the formal ones.
pub fn read(text: &str) -> Result<Vec<Part>> {
    let mut parts = vec![];
    let mut prose = String::new();
    let mut prose_at = Place { line: 1, column: 1 };
    // The fence of a code block, and where its content starts if it is formal.
    let mut open: Option<(String, Option<Place>)> = None;
    let mut formal = String::new();
    for (i, line) in text.split_inclusive('\n').enumerate() {
        let next = Place { line: i as u32 + 2, column: 1 };
        let bare = line.trim_end();
        let fence: String = bare.chars().take_while(|c| *c == '`').collect();
        match &open {
            Some((opened, at)) if fence.len() >= opened.len() && fence.len() == bare.len() => {
                match at {
                    Some(at) => {
                        let text = std::mem::take(&mut formal);
                        let items = parse(&text, *at)?;
                        parts.push(Part::Formal { at: *at, text, items });
                        prose_at = next;
                    }
                    None => prose += line,
                }
                open = None;
            }
            Some((_, Some(_))) => formal += line,
            None if fence.len() >= 3 && bare[fence.len()..].trim() == "stemma" => {
                if !prose.trim().is_empty() {
                    parts.push(Part::Prose { at: prose_at, text: std::mem::take(&mut prose) });
                }
                prose.clear();
                open = Some((fence, Some(next)));
            }
            _ => {
                if open.is_none() && fence.len() >= 3 {
                    open = Some((fence, None));
                }
                prose += line;
            }
        }
    }
    if let Some((_, Some(at))) = open {
        return error(at, "this formal block is not closed");
    }
    if !prose.trim().is_empty() {
        parts.push(Part::Prose { at: prose_at, text: prose });
    }
    Ok(parts)
}

/// All definitions and contracts of a chapter, in the order written.
pub fn items(parts: &[Part]) -> impl Iterator<Item = &Item> {
    parts.iter().flat_map(|part| match part {
        Part::Formal { items, .. } => items.as_slice(),
        Part::Prose { .. } => &[],
    })
}
