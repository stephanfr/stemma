//! Turns a chapter with everything known about it into one HTML page.
//!
//! Nothing here decides anything: the page shows what it is given. All text may
//! come from any user, so all of it is escaped.

mod markdown;

use std::fmt::Write;

pub use markdown::{escape, html as markdown, inline};

#[derive(Debug, Clone, Default)]
pub struct Page {
    pub title: String,
    /// Such as the workspace, the branch and the commit.
    pub about: Vec<(String, String)>,
    /// What the reader must know before anything else.
    pub warnings: Vec<String>,
    pub parts: Vec<Part>,
}

#[derive(Debug, Clone)]
pub enum Part {
    /// Markdown.
    Prose(String),
    Formal(Vec<Block>),
}

/// How good or bad something is, for its color. The words say it too.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tone {
    Good,
    Bad,
    Doubt,
}

/// One definition or contract.
#[derive(Debug, Clone, Default)]
pub struct Block {
    /// Becomes the address of the block in the page.
    pub id: String,
    pub text: String,
    /// The functions it is about: signature and place in the source code.
    pub code: Vec<(String, String)>,
    /// Sentences in Markdown, made from the formal text.
    pub english: Vec<String>,
    /// The same for the definitions it uses.
    pub definitions: Vec<String>,
    pub samples: Option<Table>,
    pub marks: Vec<Mark>,
}

#[derive(Debug, Clone, Default)]
pub struct Table {
    pub head: Vec<String>,
    /// `None` where the contract leaves the result open.
    pub rows: Vec<Vec<Option<String>>>,
}

/// A status with its details.
#[derive(Debug, Clone)]
pub struct Mark {
    pub tone: Tone,
    pub label: String,
    pub lines: Vec<String>,
}

pub fn html(page: &Page) -> String {
    let mut out = String::new();
    write_page(&mut out, page).expect("writing to a string cannot fail");
    out
}

fn write_page(out: &mut String, page: &Page) -> std::fmt::Result {
    writeln!(out, "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">")?;
    writeln!(out, "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">")?;
    writeln!(
        out,
        "<title>{}</title>\n<style>{STYLE}</style>\n</head>\n<body>",
        escape(&page.title)
    )?;
    write!(out, "<header><dl>")?;
    for (name, value) in &page.about {
        write!(out, "<div><dt>{}</dt><dd>{}</dd></div>", escape(name), escape(value))?;
    }
    writeln!(out, "</dl>")?;
    for warning in &page.warnings {
        writeln!(out, "<p class=\"warning\">{}</p>", escape(warning))?;
    }
    writeln!(out, "</header>\n<main>")?;
    for part in &page.parts {
        match part {
            Part::Prose(text) => out.push_str(&markdown(text)),
            Part::Formal(blocks) => blocks.iter().try_for_each(|b| write_block(out, b))?,
        }
    }
    writeln!(out, "</main>\n</body>\n</html>")
}

fn write_block(out: &mut String, block: &Block) -> std::fmt::Result {
    writeln!(out, "<section class=\"formal\" id=\"{}\">", escape(&block.id))?;
    writeln!(out, "<pre><code>{}</code></pre>", escape(&block.text))?;
    for (signature, place) in &block.code {
        writeln!(
            out,
            "<p class=\"code\"><span>In the code</span> <code>{}</code> <small>{}</small></p>",
            escape(signature),
            escape(place)
        )?;
    }
    if !block.english.is_empty() {
        writeln!(out, "<div class=\"english\"><h4>In other words</h4>")?;
        list(out, &block.english)?;
        if !block.definitions.is_empty() {
            writeln!(out, "<p>where</p>")?;
            list(out, &block.definitions)?;
        }
        writeln!(out, "</div>")?;
    }
    if let Some(table) = block.samples.as_ref().filter(|t| !t.rows.is_empty()) {
        write!(out, "<div class=\"wide\"><table><thead><tr>")?;
        for name in &table.head {
            write!(out, "<th>{}</th>", inline(name))?;
        }
        writeln!(out, "</tr></thead><tbody>")?;
        for row in &table.rows {
            write!(out, "<tr>")?;
            for cell in row {
                match cell {
                    Some(value) => write!(out, "<td>{}</td>", escape(value))?,
                    None => write!(out, "<td><em>not specified</em></td>")?,
                }
            }
            writeln!(out, "</tr>")?;
        }
        writeln!(out, "</tbody></table></div>")?;
    }
    for mark in &block.marks {
        let class = match mark.tone {
            Tone::Good => "good",
            Tone::Bad => "bad",
            Tone::Doubt => "doubt",
        };
        write!(out, "<div class=\"mark {class}\"><strong>{}</strong>", escape(&mark.label))?;
        for line in &mark.lines {
            write!(out, "<p>{}</p>", escape(line))?;
        }
        writeln!(out, "</div>")?;
    }
    writeln!(out, "</section>")
}

fn list(out: &mut String, lines: &[String]) -> std::fmt::Result {
    write!(out, "<ul>")?;
    for line in lines {
        write!(out, "<li>{}</li>", inline(line))?;
    }
    writeln!(out, "</ul>")
}

const STYLE: &str = "
:root { color-scheme: light dark; --ink: #1d2430; --soft: #5b6575; --line: #d8dde5; --page: #fff;
  --box: #f5f7fa; --good: #1a7f4b; --bad: #c0322b; --doubt: #9a6400; --link: #1f5fbf; }
@media (prefers-color-scheme: dark) { :root { --ink: #e4e8ee; --soft: #9aa5b5; --line: #353d4a;
  --page: #14181f; --box: #1c222b; --good: #57c78c; --bad: #ff8a80; --doubt: #e0b04c;
  --link: #8ab4f8; } }
* { box-sizing: border-box; }
body { margin: 0 auto; max-width: 46rem; padding: 1.5rem 1rem 5rem; background: var(--page);
  color: var(--ink); font: 1.0625rem/1.6 Georgia, 'Times New Roman', serif; }
header { font: .8125rem/1.5 system-ui, sans-serif; color: var(--soft);
  border-bottom: 1px solid var(--line); padding-bottom: .75rem; margin-bottom: 2rem; }
dl { display: flex; flex-wrap: wrap; gap: .25rem 1.5rem; margin: 0; }
dl div { display: flex; gap: .4rem; } dd { margin: 0; color: var(--ink); overflow-wrap: anywhere; }
.warning { color: var(--bad); margin: .5rem 0 0; }
h1, h2, h3, h4 { font-family: system-ui, sans-serif; line-height: 1.25; margin: 2rem 0 .75rem; }
h1 { font-size: 1.75rem; } h2 { font-size: 1.3rem; } h3 { font-size: 1.1rem; }
a { color: var(--link); }
code, pre { font-family: ui-monospace, 'SF Mono', Menlo, Consolas, monospace; font-size: .85em; }
pre { overflow-x: auto; margin: 0; padding: .75rem 1rem; background: var(--box); line-height: 1.5; }
blockquote { margin: 1rem 0; padding-left: 1rem; border-left: 3px solid var(--line);
  color: var(--soft); }
.wide { overflow-x: auto; }
table { border-collapse: collapse; font: .875rem/1.4 system-ui, sans-serif; margin: .75rem 0;
  font-variant-numeric: tabular-nums; }
th, td { text-align: left; padding: .3rem .9rem .3rem 0; border-bottom: 1px solid var(--line); }
.formal { border: 1px solid var(--line); border-radius: 6px; margin: 1.5rem 0; overflow: hidden; }
.formal > :not(pre):not(.mark) { margin-left: 1rem; margin-right: 1rem; }
.code, .english, .mark { font: .875rem/1.5 system-ui, sans-serif; }
.code { overflow-wrap: anywhere; } .code span, .code small { color: var(--soft); }
.english h4 { margin: .75rem 0 .25rem; font-size: .8125rem; color: var(--soft); }
.english ul { margin: .25rem 0; padding-left: 1.1rem; } .english p { margin: .25rem 0; }
.mark { border-top: 1px solid var(--line); padding: .5rem 1rem; }
.mark p { margin: .15rem 0; color: var(--soft); overflow-wrap: anywhere; }
.good strong { color: var(--good); } .bad strong { color: var(--bad); }
.doubt strong { color: var(--doubt); }
";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nothing_that_users_write_becomes_markup() {
        let evil = "<script>alert(1)</script>\"'&".to_string();
        let table = Table { head: vec![evil.clone()], rows: vec![vec![Some(evil.clone()), None]] };
        let mark = Mark { tone: Tone::Bad, label: evil.clone(), lines: vec![evil.clone()] };
        let block = Block {
            id: evil.clone(),
            text: evil.clone(),
            code: vec![(evil.clone(), evil.clone())],
            english: vec![evil.clone()],
            definitions: vec![evil.clone()],
            samples: Some(table),
            marks: vec![mark],
        };
        let page = Page {
            title: evil.clone(),
            about: vec![(evil.clone(), evil.clone())],
            warnings: vec![evil.clone()],
            parts: vec![Part::Prose(evil), Part::Formal(vec![block])],
        };
        let html = html(&page);
        assert!(!html.contains("<script"), "{html}");
        assert_eq!(html.matches("&lt;script&gt;").count(), 15);
    }
}
