//! The part of Markdown that chapters use: headings, paragraphs, lists, quotes,
//! tables, code, emphasis and links. Anything else stays as it is written.

pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out += "&amp;",
            '<' => out += "&lt;",
            '>' => out += "&gt;",
            '"' => out += "&quot;",
            '\'' => out += "&#39;",
            _ => out.push(c),
        }
    }
    out
}

/// Quotes inside quotes and lists inside lists.
const DEPTH: usize = 8;

pub fn html(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = String::new();
    blocks(&lines, 0, &mut out);
    out
}

enum Marker {
    Bullet,
    Number,
}

/// The marker of a list item and the width in front of its text.
fn item(line: &str) -> Option<(Marker, usize)> {
    let indent = line.len() - line.trim_start().len();
    let rest = line.trim_start();
    if ["- ", "* ", "+ "].iter().any(|m| rest.starts_with(m)) {
        return Some((Marker::Bullet, indent + 2));
    }
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    let numbered = (1..=9).contains(&digits) && rest[digits..].starts_with(". ");
    numbered.then_some((Marker::Number, indent + digits + 2))
}

fn heading(line: &str) -> Option<(usize, &str)> {
    let level = line.bytes().take_while(|b| *b == b'#').count();
    let rest = &line[level..];
    ((1..=6).contains(&level) && rest.starts_with(' ')).then(|| (level, rest.trim()))
}

fn fence(line: &str) -> Option<usize> {
    let ticks = line.trim_start().bytes().take_while(|b| *b == b'`').count();
    (ticks >= 3).then_some(ticks)
}

fn cells(line: &str) -> Vec<String> {
    let line = line.trim();
    let line = line.strip_prefix('|').unwrap_or(line);
    let line = line.strip_suffix('|').unwrap_or(line);
    let mut cells = vec![String::new()];
    let mut code = false;
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' if chars.peek() == Some(&'|') => {
                chars.next();
                cells.last_mut().expect("never empty").push('|');
            }
            '|' if !code => cells.push(String::new()),
            _ => {
                code ^= c == '`';
                cells.last_mut().expect("never empty").push(c);
            }
        }
    }
    cells.iter().map(|c| c.trim().to_string()).collect()
}

fn is_rule(line: &str) -> bool {
    line.contains('|')
        && cells(line)
            .iter()
            .all(|c| c.contains('-') && c.trim_matches(':').bytes().all(|b| b == b'-'))
}

fn blocks(lines: &[&str], depth: usize, out: &mut String) {
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if line.trim().is_empty() {
            i += 1;
        } else if let Some(ticks) = fence(line) {
            let end = (i + 1..lines.len())
                .find(|j| fence(lines[*j]).is_some_and(|t| t >= ticks))
                .unwrap_or(lines.len());
            *out +=
                &format!("<pre><code>{}\n</code></pre>\n", escape(&lines[i + 1..end].join("\n")));
            i = end + 1;
        } else if let Some((level, text)) = heading(line) {
            *out += &format!("<h{level}>{}</h{level}>\n", inline(text));
            i += 1;
        } else if line.starts_with('>') && depth < DEPTH {
            let end = (i..lines.len()).find(|j| !lines[*j].starts_with('>')).unwrap_or(lines.len());
            let inner: Vec<&str> =
                lines[i..end].iter().map(|l| l[1..].strip_prefix(' ').unwrap_or(&l[1..])).collect();
            *out += "<blockquote>\n";
            blocks(&inner, depth + 1, out);
            *out += "</blockquote>\n";
            i = end;
        } else if line.contains('|') && lines.get(i + 1).is_some_and(|l| is_rule(l)) {
            *out += "<div class=\"wide\"><table><thead><tr>";
            let head = cells(line);
            head.iter().for_each(|c| *out += &format!("<th>{}</th>", inline(c)));
            *out += "</tr></thead><tbody>\n";
            i += 2;
            while i < lines.len() && lines[i].contains('|') {
                *out += "<tr>";
                cells(lines[i]).iter().for_each(|c| *out += &format!("<td>{}</td>", inline(c)));
                *out += "</tr>\n";
                i += 1;
            }
            *out += "</tbody></table></div>\n";
        } else if let (Some((marker, _)), true) = (item(line), depth < DEPTH) {
            i = list(lines, i, marker, depth, out);
        } else {
            let end =
                (i + 1..lines.len()).find(|j| ends_paragraph(lines[*j])).unwrap_or(lines.len());
            let text: Vec<&str> = lines[i..end].iter().map(|l| l.trim()).collect();
            *out += &format!("<p>{}</p>\n", inline(&text.join("\n")));
            i = end;
        }
    }
}

fn ends_paragraph(line: &str) -> bool {
    line.trim().is_empty()
        || line.starts_with('>')
        || heading(line).is_some()
        || fence(line).is_some()
        || item(line).is_some()
}

/// Writes the list that starts at line `i`. Returns the line after it.
fn list(lines: &[&str], mut i: usize, first: Marker, depth: usize, out: &mut String) -> usize {
    let tag = if matches!(first, Marker::Bullet) { "ul" } else { "ol" };
    *out += &format!("<{tag}>\n");
    while let Some((marker, width)) = lines.get(i).and_then(|l| item(l)) {
        if matches!(marker, Marker::Bullet) != matches!(first, Marker::Bullet) {
            break;
        }
        // Its other lines are indented as far as its text, or follow directly.
        let mut inner = vec![&lines[i][width..]];
        i += 1;
        while i < lines.len() {
            let line = lines[i];
            let indent = line.len() - line.trim_start().len();
            let next_belongs =
                || lines.get(i + 1).is_some_and(|l| l.starts_with(' ') && !l.trim().is_empty());
            if line.trim().is_empty() && next_belongs() {
                inner.push("");
            } else if !line.trim().is_empty() && indent > 0 {
                // Cut at a character, whatever the text is.
                inner.push(if indent >= width { &line[width..] } else { line.trim_start() });
            } else {
                break;
            }
            i += 1;
        }
        let mut text = String::new();
        blocks(&inner, depth + 1, &mut text);
        // One paragraph needs no space around it.
        let one = text.strip_prefix("<p>").and_then(|t| t.strip_suffix("</p>\n"));
        let one = one.filter(|t| !t.contains("<p>")).map(String::from);
        *out += &format!("<li>{}</li>\n", one.unwrap_or(text));
        while lines.get(i).is_some_and(|l| l.trim().is_empty())
            && lines.get(i + 1).is_some_and(|l| item(l).is_some())
        {
            i += 1;
        }
    }
    *out += &format!("</{tag}>\n");
    i
}

/// Code, emphasis and links inside a line.
pub fn inline(text: &str) -> String {
    nested(text, 0)
}

/// How far a mark looks for its other half. Without a limit, a long text of
/// marks without one would take forever.
const REACH: usize = 4000;

fn nested(text: &str, depth: usize) -> String {
    if depth > DEPTH {
        return escape(text);
    }
    let mut out = String::new();
    let mut all = text;
    let mut before = ' ';
    while let Some(c) = all.chars().next() {
        let mut reach = all.len().min(REACH);
        while !all.is_char_boundary(reach) {
            reach -= 1;
        }
        let rest = &all[..reach];
        let mut used = c.len_utf8();
        let mut done = None;
        if c == '\\' {
            if let Some(next) = rest[1..].chars().next().filter(char::is_ascii_punctuation) {
                done = Some(escape(&next.to_string()));
                used = 2;
            }
        } else if c == '`' {
            let ticks = rest.bytes().take_while(|b| *b == b'`').count();
            let fence = &rest[..ticks];
            if let Some(end) = rest[ticks..].find(fence) {
                done = Some(format!("<code>{}</code>", escape(rest[ticks..ticks + end].trim())));
                used = end + 2 * ticks;
            }
        } else if c == '*' || (c == '_' && !before.is_alphanumeric()) {
            let mark = if rest[1..].starts_with(c) { &rest[..2] } else { &rest[..1] };
            let inner = &rest[mark.len()..];
            let end = inner.match_indices(mark).map(|(i, _)| i).find(|i| {
                let after = inner[i + mark.len()..].chars().next();
                *i > 0
                    && !inner[..*i].ends_with(char::is_whitespace)
                    && (c == '*' || !after.is_some_and(char::is_alphanumeric))
            });
            if let Some(end) = end.filter(|_| !inner.starts_with(char::is_whitespace)) {
                let tag = if mark.len() == 2 { "strong" } else { "em" };
                done = Some(format!("<{tag}>{}</{tag}>", nested(&inner[..end], depth + 1)));
                used = end + 2 * mark.len();
            }
        } else if c == '['
            && let Some(close) = rest.find("](")
            && let Some(end) = rest[close..].find(')')
            && let Some(target) = link(&rest[close + 2..close + end])
        {
            let label = nested(&rest[1..close], depth + 1);
            done = Some(format!("<a href=\"{}\" rel=\"noreferrer\">{label}</a>", escape(target)));
            used = close + end + 1;
        }
        out += &done.unwrap_or_else(|| escape(&rest[..used]));
        before = rest[..used].chars().next_back().unwrap_or(' ');
        all = &all[used..];
    }
    out
}

/// Only addresses that cannot run anything.
fn link(target: &str) -> Option<&str> {
    let target = target.trim();
    let web = target.starts_with("https://") || target.starts_with("http://");
    // `javascript:` and others have a colon before any slash.
    let front = target.split(['/', '#', '?']).next().unwrap_or("");
    (web || !front.contains(':')).then_some(target).filter(|t| !t.contains(char::is_whitespace))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_markup() {
        for (text, wanted) in [
            ("a *b* **c** `d<e`", "a <em>b</em> <strong>c</strong> <code>d&lt;e</code>"),
            ("2 * 3 * 4", "2 * 3 * 4"),
            ("snake_case_name _x_", "snake_case_name <em>x</em>"),
            ("[a](https://b.c/d)", "<a href=\"https://b.c/d\" rel=\"noreferrer\">a</a>"),
            ("[a](javascript:alert(1))", "[a](javascript:alert(1))"),
            ("[a](\"onclick=x)", "<a href=\"&quot;onclick=x\" rel=\"noreferrer\">a</a>"),
            (r"\*a\* `unclosed", "*a* `unclosed"),
            ("“é*ü*”", "“é<em>ü</em>”"),
        ] {
            assert_eq!(inline(text), wanted);
        }
    }

    #[test]
    fn blocks_of_all_kinds() {
        let text = "# A\n\none\ntwo\n\n- x\n- y\n  z\n\n1. n\n\n> q\n>\n> | a | b |\n> | --- | --- |\n\
                    > | 1 | `|` |\n\n```text\n<raw>\n```\n";
        let wanted = "<h1>A</h1>\n<p>one\ntwo</p>\n<ul>\n<li>x</li>\n<li>y\nz</li>\n</ul>\n<ol>\n\
                      <li>n</li>\n</ol>\n<blockquote>\n<p>q</p>\n<div class=\"wide\"><table><thead>\
                      <tr><th>a</th><th>b</th></tr></thead><tbody>\n<tr><td>1</td><td><code>|</code>\
                      </td></tr>\n</tbody></table></div>\n</blockquote>\n<pre><code>&lt;raw&gt;\n\
                      </code></pre>\n";
        assert_eq!(html(text), wanted);
    }

    #[test]
    fn hostile_text_is_quick() {
        let start = std::time::Instant::now();
        inline(&"*_".repeat(50_000));
        inline(&"[a ".repeat(50_000));
        html(&"> ".repeat(50_000));
        html(&"- ".repeat(50_000));
        assert!(start.elapsed().as_secs() < 20);
    }

    /// Any text gives a page: nothing panics or loops, whatever it holds.
    #[test]
    fn odd_text() {
        let pieces =
            ["-", " ", "é", "*", "`", "\n", "|", ">", "1.", "[", "](", ")", "#", "\\", "_"];
        let mut state = 1u32;
        for _ in 0..20_000 {
            let mut text = String::new();
            for _ in 0..12 {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                text += pieces[(state >> 16) as usize % pieces.len()];
            }
            html(&text);
        }
    }
}
