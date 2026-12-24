//! `stemma show`: source lines beside the code the compiler made of them.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;

use clap::Args;
use stemma_core::ast::{Location, Package, SymbolKind};
use stemma_core::listing::{Function, Listing, Source};

use crate::{Result, files};

#[derive(Args)]
pub struct Show {
    /// A function's name, or part of it, as in the source or in the compiled code
    #[arg(required_unless_present = "coverage")]
    function: Option<String>,
    /// Report how much of the code has a source line, instead of showing it
    #[arg(long, conflicts_with = "function")]
    coverage: bool,
    /// With --coverage: fail if fewer instructions than this have a source line
    #[arg(long, value_name = "PERCENT", requires = "coverage")]
    at_least: Option<f64>,
    #[arg(long)]
    package: PathBuf,
    #[arg(long)]
    listing: PathBuf,
    /// Where the source is: DIR for the project, NAME=DIR for another repository
    #[arg(long, value_name = "[NAME=]DIR")]
    source: Vec<String>,
}

/// At most this many names are listed when a request fits several functions.
const NAMES_SHOWN: usize = 20;

impl Show {
    pub fn run(self) -> Result {
        let (package, listing) = files::listing(&self.listing, &self.package)?;
        let Some(wanted) = &self.function else {
            let (mapped, report) = coverage(&package, &listing);
            print!("{report}");
            return Ok(self.at_least.is_none_or(|wanted| mapped >= wanted));
        };
        let function = match find(&listing, wanted)[..] {
            [one] => one,
            [] => return Err(format!("no compiled function matches {wanted:?}").into()),
            ref several => {
                println!("{} compiled functions match {wanted:?}:", several.len());
                for f in several.iter().take(NAMES_SHOWN) {
                    println!("  {}\n    {}", f.name, f.instance);
                }
                if several.len() > NAMES_SHOWN {
                    println!("  … and {} more", several.len() - NAMES_SHOWN);
                }
                return Ok(false);
            }
        };
        let symbol = package.symbols.iter().find(|s| Some(&s.id) == function.symbol.as_ref());
        let mut sources = Sources::new(&self.source);
        print!("{}", side_by_side(function, symbol.map(|s| &s.location), &mut sources));
        Ok(true)
    }
}

/// An exact match wins over partial ones.
fn find<'a>(listing: &'a Listing, wanted: &str) -> Vec<&'a Function> {
    let matching = |test: &dyn Fn(&str) -> bool| -> Vec<&Function> {
        listing.functions.iter().filter(|f| test(&f.name) || test(&f.instance)).collect()
    };
    let exact = matching(&|name| name == wanted);
    if exact.is_empty() { matching(&|name| name.contains(wanted)) } else { exact }
}

struct Sources {
    directories: HashMap<String, PathBuf>,
    files: HashMap<String, Option<Vec<String>>>,
}

impl Sources {
    fn new(directories: &[String]) -> Self {
        let split = |d: &String| match d.split_once('=') {
            Some((name, directory)) => (name.to_string(), directory.into()),
            None => (String::new(), d.into()),
        };
        Sources { directories: directories.iter().map(split).collect(), files: HashMap::new() }
    }

    /// `None` if the file is not at hand. Files of other repositories are named
    /// `@repository/path`.
    fn line(&mut self, source: &Source) -> Option<&str> {
        let lines = self.files.entry(source.file.clone()).or_insert_with(|| {
            let (repository, path) = match source.file.strip_prefix('@') {
                Some(rest) => rest.split_once('/')?,
                None => ("", source.file.as_str()),
            };
            let bytes = std::fs::read(self.directories.get(repository)?.join(path)).ok()?;
            Some(String::from_utf8_lossy(&bytes).lines().map(str::to_string).collect())
        });
        lines.as_ref()?.get(source.line as usize - 1).map(String::as_str)
    }
}

fn side_by_side(function: &Function, written: Option<&Location>, sources: &mut Sources) -> String {
    let mut out = format!("{}\n", function.name);
    if let Some(l) = written {
        out += &format!("{}:{}-{}\n", l.file, l.begin.line, l.end.line);
    }
    let mut shown: Option<(&str, u32)> = None;
    for line in &function.lines {
        match &line.source {
            Some(source) if shown != Some((&source.file, source.line)) => {
                if shown.map(|(file, _)| file) != Some(&source.file) {
                    out += &format!("\n{}\n", source.file);
                }
                let text = sources.line(source).unwrap_or("(source not available)");
                out += &format!("{:>5} | {}\n", source.line, text.trim_end());
                shown = Some((&source.file, source.line));
            }
            _ => {}
        }
        let indent = if line.instruction { "            " } else { "          " };
        out += &format!("{indent}{}", line.text);
        if let Some(note) = &line.note {
            out += &format!("    ; {note}");
        }
        out.push('\n');
    }
    out
}

/// Counts instructions by whether, and why not, they have a source line.
///
/// A check on the mapping itself follows: a recorded line should lie within the
/// function it is said to come from. Constructors also run the default values
/// written beside the fields.
fn coverage(package: &Package, listing: &Listing) -> (f64, String) {
    let written: HashMap<_, _> = package.symbols.iter().map(|s| (&s.id, &s.location)).collect();
    let fields = package.symbols.iter().filter(|s| s.kind == SymbolKind::Field);
    let defaults: HashSet<_> = fields
        .flat_map(|s| {
            (s.location.begin.line..=s.location.end.line).map(|l| (s.location.file.as_str(), l))
        })
        .collect();
    let mut outside = 0;
    for f in &listing.functions {
        let Some(range) = f.symbol.as_ref().map(|id| written[id]) else { continue };
        let recorded = f.lines.iter().filter(|l| l.instruction && l.note.is_none());
        for source in recorded.filter_map(|l| l.source.as_ref()) {
            let lines = range.begin.line..=range.end.line;
            let inside = source.file == range.file && lines.contains(&source.line);
            let default = defaults.contains(&(source.file.as_str(), source.line));
            outside += usize::from(!inside && !default);
        }
    }
    let (mut total, mut direct, mut nearest) = (0usize, 0usize, 0usize);
    let mut without: BTreeMap<&str, usize> = BTreeMap::new();
    for line in listing.functions.iter().flat_map(|f| &f.lines).filter(|l| l.instruction) {
        total += 1;
        match (&line.source, &line.note) {
            (Some(_), None) => direct += 1,
            (Some(_), Some(_)) => nearest += 1,
            (None, note) => *without.entry(note.as_deref().unwrap_or("unknown")).or_default() += 1,
        }
    }
    let percent = |n: usize| 100.0 * n as f64 / total.max(1) as f64;
    let row = |n: usize, what: &str| format!("{n:>9}  {:>6.2}%  {what}\n", percent(n));
    let mut out = format!("{} functions, {total} instructions\n", listing.functions.len());
    out += &row(direct + nearest, "have a source line");
    out += &row(direct, "  recorded by the compiler");
    out += &row(nearest, "  made up by the compiler, given the nearest line");
    let mut without: Vec<_> = without.into_iter().collect();
    without.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    for (reason, n) in without {
        out += &row(n, &format!("have none: {reason}"));
    }
    let unnamed = listing.functions.iter().filter(|f| f.symbol.is_none()).count();
    out += &format!("{outside} recorded lines lie outside the function they belong to\n");
    out += &format!("{unnamed} functions were made up by the compiler\n");
    (percent(direct + nearest), out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use stemma_core::listing::Line;

    fn line(text: &str, source: Option<u32>, note: Option<&str>) -> Line {
        let source = source.map(|line| Source { file: "a.cpp".into(), line, column: 1 });
        Line { text: text.into(), instruction: true, source, note: note.map(Into::into) }
    }

    fn package() -> Package {
        let text = include_str!("../../../tests/core/sample.core");
        stemma_core::read_text(text).unwrap()
    }

    #[test]
    fn coverage_notices_lines_outside_the_function() {
        // The sample's `other` is written on line 1 of src/all.cpp.
        let mut listing = sample();
        listing.functions.truncate(1);
        listing.functions[0].symbol = Some("c:@F@other".into());
        for line in &mut listing.functions[0].lines {
            line.source = Some(Source { file: "src/all.cpp".into(), line: 1, column: 1 });
            line.note = None;
        }
        assert!(coverage(&package(), &listing).1.contains("\n0 recorded lines"));
        // Line 2 holds a field, whose default value a constructor would run.
        for (line, outside) in [(2, "\n0 recorded lines"), (8, "\n1 recorded lines")] {
            listing.functions[0].lines[0].source.as_mut().unwrap().line = line;
            assert!(coverage(&package(), &listing).1.contains(outside), "line {line}");
        }
    }

    fn sample() -> Listing {
        let lines = vec![
            line("%x = alloca i32", Some(1), Some("storage of `x`")),
            line("%tmp = alloca i32", None, Some("a temporary")),
            line("store i32 1, ptr %x", Some(2), None),
            line("ret void", Some(2), None),
        ];
        let function = |name: &str| Function {
            instance: format!("_Z{name}"),
            symbol: None,
            name: name.into(),
            lines: lines.clone(),
        };
        Listing { code: "LLVM IR".into(), functions: vec![function("f"), function("fg")] }
    }

    #[test]
    fn an_exact_name_wins() {
        let listing = sample();
        assert_eq!(find(&listing, "f").len(), 1);
        assert_eq!(find(&listing, "_Zf").len(), 1);
        assert_eq!(find(&listing, "Z").len(), 2);
        assert!(find(&listing, "h").is_empty());
    }

    #[test]
    fn a_source_line_is_printed_once_for_its_instructions() {
        let shown = side_by_side(&sample().functions[0], None, &mut Sources::new(&[]));
        assert_eq!(shown.matches("    2 | ").count(), 1);
        assert!(shown.contains("alloca i32    ; a temporary"));
    }

    #[test]
    fn coverage_counts_only_real_source_lines() {
        let (mapped, report) = coverage(&package(), &sample());
        assert_eq!(mapped, 75.0);
        assert!(report.contains("6   75.00%  have a source line"), "{report}");
        assert!(report.contains("2   25.00%  have none: a temporary"), "{report}");
    }
}
