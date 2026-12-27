//! The text of formal blocks, read.

use num_bigint::BigInt;

use crate::syntax::*;
use crate::{Place, Result, error, limits};

/// Words with a fixed meaning. A later milestone gives the last one its own.
const RESERVED: &[&str] = &[
    "define",
    "contract",
    "let",
    "requires",
    "when",
    "otherwise",
    "returns",
    "raises",
    "unspecified",
    "assumed",
    "because",
    "and",
    "or",
    "not",
    "true",
    "false",
    "old",
    "always",
    "loop",
    "keeps",
    "nothing",
    "changes",
    "leaves",
    "if",
    "else",
    "for",
    "decreases",
    "requirement",
];

const LATER: &[&str] = &["nothing"];

/// What a definition cannot be called, though a parameter can.
const BUILT_IN: &[&str] =
    &["memory", "readable", "writable", "holds", "size", "apart", "waits", "nobody_waits"];

/// Longest first.
const SYMBOLS: &[&str] = &[
    "==", "!=", "<=", ">=", "..", "<", ">", "=", "+", "-", "*", "^", "(", ")", "[", "]", ",", ":",
    ".",
];

/// Reads the items of one formal block. `start` is where the block begins in
/// its file, so that errors point there.
pub fn parse(text: &str, start: Place) -> Result<Vec<Item>> {
    Ok(pieces(text, start)?.into_iter().map(|p| p.item).collect())
}

/// An item with its text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Piece<'a> {
    /// The blank space in front of it.
    pub before: &'a str,
    /// With the comments in front of it.
    pub text: &'a str,
    pub item: Item,
}

/// Like `parse`, and splits the text into its items.
pub fn pieces(text: &str, start: Place) -> Result<Vec<Piece<'_>>> {
    if text.len() > limits::TEXT {
        return error(start, "this block is too large");
    }
    let mut parser = Parser { rest: text, at: start, depth: 0, used: 0, read: 0 };
    let mut items = vec![];
    let mut done = 0;
    loop {
        // Reading an item can skip the blanks and comments after it, which
        // belong to the next one.
        let (token, at) = parser.peek()?;
        let item = match token {
            Token::End => return Ok(items),
            Token::Word("define") => Item::Define(parser.define()?),
            Token::Word("contract") => Item::Contract(parser.contract()?),
            Token::Word("loop") => Item::Loop(parser.a_loop()?),
            Token::Word("type") => Item::Type(parser.a_type()?),
            Token::Word("requirement") => Item::Requirement(parser.requirement()?),
            other => {
                let message = "expected `define`, `contract`, `loop`, `type` or `requirement`";
                return error(at, format!("{message}, not {other}"));
            }
        };
        let piece = &text[done..parser.used];
        done = parser.used;
        let own = piece.trim_start();
        items.push(Piece { before: &piece[..piece.len() - own.len()], text: own, item });
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Token<'a> {
    Word(&'a str),
    Number(&'a str),
    Symbol(&'static str),
    End,
}

impl std::fmt::Display for Token<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Token::Word(s) | Token::Number(s) => write!(f, "`{s}`"),
            Token::Symbol(s) => write!(f, "`{s}`"),
            Token::End => write!(f, "the end of the block"),
        }
    }
}

/// Whether the item before it is over.
fn starts_item(token: Token) -> bool {
    let words = ["define", "contract", "loop", "type", "requirement"];
    token == Token::End || matches!(token, Token::Word(word) if words.contains(&word))
}

struct Parser<'a> {
    rest: &'a str,
    at: Place,
    depth: u32,
    /// The bytes read so far, and those up to the end of the last token.
    read: usize,
    used: usize,
}

impl<'a> Parser<'a> {
    // The text. Names of functions and types are not made of tokens, so tokens
    // are read only when they are needed.

    fn skip(&mut self, length: usize) -> &'a str {
        let (skipped, rest) = self.rest.split_at(length);
        for c in skipped.chars() {
            if c == '\n' {
                self.at = Place { line: self.at.line + 1, column: 1 };
            } else {
                self.at.column += 1;
            }
        }
        self.rest = rest;
        self.read += length;
        if !skipped.trim().is_empty() && !skipped.starts_with('#') {
            self.used = self.read - (skipped.len() - skipped.trim_end().len());
        }
        skipped
    }

    /// Skips blanks and comments, which start with `#`.
    fn blanks(&mut self) {
        loop {
            let blank = self.rest.len() - self.rest.trim_start().len();
            let length = match self.rest.starts_with('#') {
                true => self.rest.find('\n').unwrap_or(self.rest.len()),
                false => blank,
            };
            if length == 0 {
                return;
            }
            self.skip(length);
        }
    }

    /// The next token, its place and its length.
    fn token(&mut self) -> Result<(Token<'a>, Place, usize)> {
        self.blanks();
        let (rest, at) = (self.rest, self.at);
        let run = |accept: fn(char) -> bool| rest.find(|c| !accept(c)).unwrap_or(rest.len());
        let Some(first) = rest.chars().next() else { return Ok((Token::End, at, 0)) };
        if first.is_alphabetic() || first == '_' {
            let n = run(|c| c.is_alphanumeric() || c == '_');
            return Ok((Token::Word(&rest[..n]), at, n));
        }
        if first.is_ascii_digit() {
            let n = run(|c| c.is_alphanumeric() || c == '_');
            let digits = &rest[..n];
            if !digits.bytes().all(|b| b.is_ascii_digit()) || (n > 1 && first == '0') {
                return error(at, format!("`{digits}` is not a decimal number"));
            }
            if n > limits::DIGITS {
                return error(at, "this number is too long");
            }
            return Ok((Token::Number(digits), at, n));
        }
        match SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
            Some(symbol) => Ok((Token::Symbol(symbol), at, symbol.len())),
            None => error(at, format!("unexpected `{first}`")),
        }
    }

    fn peek(&mut self) -> Result<(Token<'a>, Place)> {
        self.token().map(|(token, at, _)| (token, at))
    }

    fn next(&mut self) -> Result<(Token<'a>, Place)> {
        let (token, at, length) = self.token()?;
        self.skip(length);
        Ok((token, at))
    }

    fn take(&mut self, wanted: Token<'static>) -> Result<bool> {
        let found = self.peek()?.0 == wanted;
        if found {
            self.next()?;
        }
        Ok(found)
    }

    fn expect(&mut self, wanted: Token<'static>) -> Result<Place> {
        match self.next()? {
            (token, at) if token == wanted => Ok(at),
            (token, at) => error(at, format!("expected {wanted}, not {token}")),
        }
    }

    fn name(&mut self, what: &str) -> Result<(String, Place)> {
        match self.next()? {
            (Token::Word(word), at) if RESERVED.contains(&word) => {
                error(at, format!("`{word}` has a fixed meaning, so it cannot name {what}"))
            }
            (Token::Word(word), at) if fixed_width(word).is_some() || word == "bool" => {
                error(at, format!("`{word}` is a type, so it cannot name {what}"))
            }
            (Token::Word(word), at) => Ok((word.into(), at)),
            (token, at) => error(at, format!("expected the name of {what}, not {token}")),
        }
    }

    // Items

    fn define(&mut self) -> Result<Define> {
        self.expect(Token::Word("define"))?;
        let (name, at) = self.name("a definition")?;
        if BUILT_IN.contains(&name.as_str()) {
            return error(at, format!("`{name}` has a fixed meaning"));
        }
        let given = self.peek()?.0 == Token::Symbol("(");
        let params = if given { self.params(false)? } else { vec![] };
        self.expect(Token::Symbol("="))?;
        let value = self.expr()?;
        let decreases = match self.take(Token::Word("decreases"))? {
            true => Some(self.expr()?),
            false => None,
        };
        Ok(Define { at, name, params, value, decreases })
    }

    /// A method can also have `this`, whose type its name says.
    fn params(&mut self, method: bool) -> Result<Vec<Param>> {
        self.expect(Token::Symbol("("))?;
        let mut params: Vec<Param> = vec![];
        if self.take(Token::Symbol(")"))? {
            return Ok(params);
        }
        loop {
            let (name, at) = self.name("a parameter")?;
            if params.iter().any(|p| p.name == name) {
                return error(at, format!("there are two parameters `{name}`"));
            }
            let ty = if method && params.is_empty() && name == "this" {
                String::new()
            } else {
                self.expect(Token::Symbol(":"))?;
                self.type_name()?
            };
            params.push(Param { at, name, ty });
            match self.next()? {
                (Token::Symbol(","), _) => {}
                (Token::Symbol(")"), _) => return Ok(params),
                (token, at) => return error(at, format!("expected `,` or `)`, not {token}")),
            }
        }
    }

    /// Up to the comma or parenthesis that ends it. Languages write types in
    /// very different ways.
    fn type_name(&mut self) -> Result<String> {
        self.blanks();
        let (mut open, mut end) = (0u32, self.rest.len());
        for (i, c) in self.rest.char_indices() {
            match c {
                ',' | ')' if open == 0 => {
                    end = i;
                    break;
                }
                '\n' => {
                    end = i;
                    break;
                }
                '<' | '(' | '[' => open += 1,
                '>' | ')' | ']' => open = open.saturating_sub(1),
                _ => {}
            }
        }
        let at = self.at;
        let name = self.skip(end).trim();
        if name.is_empty() { error(at, "expected a type") } else { Ok(name.into()) }
    }

    /// The name of a function, up to its parameters. An operator's name can
    /// hold parentheses itself: `operator()(a: int32)`.
    fn function_name(&mut self) -> Result<(String, Place)> {
        self.blanks();
        let at = self.at;
        let line = self.rest.lines().next().unwrap_or("");
        let starts_params = |i: usize| {
            let after = line[i + 1..].trim_start();
            match after.strip_prefix(')') {
                Some(rest) => !rest.trim_start().starts_with('('),
                None => {
                    let word = |c: char| c.is_alphanumeric() || c == '_';
                    let n = after.find(|c| !word(c)).unwrap_or(after.len());
                    let colon = after[n..].trim_start();
                    // Parameters may go on in the next line.
                    after.is_empty()
                        || (&after[..n] == "this" && colon.starts_with([',', ')']))
                        || (n > 0 && colon.starts_with(':') && !colon.starts_with("::"))
                }
            }
        };
        let end = line.match_indices('(').map(|(i, _)| i).find(|i| starts_params(*i));
        let Some(end) = end else {
            return error(at, "a contract needs the function's name and its parameters");
        };
        let name = self.skip(end).trim();
        if name.is_empty() {
            return error(at, "expected the name of a function");
        }
        Ok((name.into(), at))
    }

    fn a_let(&mut self) -> Result<Let> {
        self.next()?;
        let (name, at) = self.name("a value")?;
        self.expect(Token::Symbol("="))?;
        Ok(Let { at, name, value: self.expr()? })
    }

    /// `loop 1 of function(…)` with what it keeps.
    fn a_loop(&mut self) -> Result<Loop> {
        self.expect(Token::Word("loop"))?;
        let (token, at) = self.next()?;
        let number = match token {
            Token::Number(digits) => digits.parse().ok().filter(|n| *n > 0),
            _ => None,
        };
        let Some(number) = number else {
            return error(at, "expected the number of the loop, counted from 1");
        };
        self.expect(Token::Word("of"))?;
        let (function, at) = self.function_name()?;
        let params = self.params(true)?;
        let mut l = Loop { at, number, function, params, lets: vec![], keeps: vec![] };
        loop {
            match self.peek()? {
                (Token::Word("let"), _) if l.keeps.is_empty() => l.lets.push(self.a_let()?),
                (Token::Word("let"), at) => {
                    return error(at, "`let` comes before what the loop keeps");
                }
                (Token::Word("keeps"), _) => {
                    self.next()?;
                    l.keeps.push(self.expr()?);
                }
                (token, _) if starts_item(token) => break,
                (token, at) => return error(at, format!("expected `keeps`, not {token}")),
            }
        }
        if l.keeps.is_empty() {
            return error(l.at, "this does not say what the loop keeps");
        }
        Ok(l)
    }

    /// `type T` with what always holds for its objects. The name takes up the
    /// rest of the line, since languages write types in very different ways.
    fn a_type(&mut self) -> Result<Type> {
        self.expect(Token::Word("type"))?;
        self.blanks();
        let at = self.at;
        let line = self.rest.lines().next().unwrap_or("");
        let name = self.skip(line.find('#').unwrap_or(line.len())).trim();
        if name.is_empty() {
            return error(at, "expected a type");
        }
        let mut t = Type {
            at,
            name: name.into(),
            tasks: vec![],
            stream: None,
            positions: vec![],
            always: vec![],
            ring: None,
            changes: vec![],
            owns: vec![],
            plays: vec![],
        };
        loop {
            let (token, at) = self.peek()?;
            match token {
                Token::Word("always") => {
                    self.next()?;
                    t.always.push(self.expr()?);
                }
                token if starts_item(token) => break,
                Token::Word(task) if t.tasks.iter().any(|one| one.name == task) => {
                    self.of_task(&mut t)?;
                }
                Token::Word("tasks") if t.tasks.is_empty() => {
                    self.next()?;
                    loop {
                        let (name, at) = self.name("a task")?;
                        let fixed = ["tasks", "stream", "position", "ring"];
                        if fixed.contains(&name.as_str()) {
                            return error(at, format!("`{name}` has a fixed meaning here"));
                        }
                        if t.tasks.iter().any(|one| one.name == name) {
                            return error(at, format!("there are two tasks `{name}`"));
                        }
                        t.tasks.push(Name { at, name });
                        if !self.take(Token::Symbol(","))? {
                            break;
                        }
                    }
                }
                Token::Word("stream") => {
                    self.next()?;
                    let (name, at) = self.name("a stream")?;
                    if t.stream.replace(Name { at, name }).is_some() {
                        return error(at, "a type can only have one stream so far");
                    }
                }
                Token::Word("position") => {
                    self.next()?;
                    let (name, at) = self.name("a position")?;
                    self.expect(Token::Word("is"))?;
                    let rest = self.expr()?;
                    self.expect(Token::Word("every"))?;
                    t.positions.push(Position { at, name, rest, every: self.expr()? });
                }
                Token::Word("ring") => {
                    self.next()?;
                    let memory = self.expr()?;
                    self.expect(Token::Word("holds"))?;
                    let holds = self.expr()?;
                    if t.ring.replace(Ring { at, memory, holds }).is_some() {
                        return error(at, "a type can only have one ring so far");
                    }
                }
                token => {
                    let message = "expected `always`, `tasks`, `stream`, `position`, `ring` or \
                                   the name of a task";
                    return error(at, format!("{message}, not {token}"));
                }
            }
        }
        if t.expressions().next().is_none() {
            return error(at, "this does not say what always holds");
        }
        Ok(t)
    }

    /// `task changes a, b where …`, `task owns a, b` or `task is role of a,
    /// role of b`
    fn of_task(&mut self, t: &mut Type) -> Result<()> {
        let (task, at) = self.name("a task")?;
        match self.next()? {
            (Token::Word("changes"), _) => {
                let fields = self.fields()?;
                let only = match self.take(Token::Word("where"))? {
                    true => Some(self.expr()?),
                    false => None,
                };
                t.changes.push(Step { at, task, fields, only });
            }
            (Token::Word("owns"), _) => {
                let fields = self.fields()?;
                t.owns.push(Owns { at, task, fields });
            }
            (Token::Word("is"), _) => loop {
                let (role, at) = self.name("a task")?;
                self.expect(Token::Word("of"))?;
                let of = self.expr()?;
                t.plays.push(Plays { at, task: task.clone(), role, of });
                if !self.take(Token::Symbol(","))? {
                    break;
                }
            },
            (token, at) => {
                let message = "expected `changes`, `owns` or `is`";
                return error(at, format!("{message}, not {token}"));
            }
        }
        Ok(())
    }

    /// One or more, separated by commas.
    fn fields(&mut self) -> Result<Vec<Expr>> {
        let mut fields = vec![self.expr()?];
        while self.take(Token::Symbol(","))? {
            fields.push(self.expr()?);
        }
        Ok(fields)
    }

    /// `requirement "…"` with what it says, and which contracts meet it.
    fn requirement(&mut self) -> Result<Requirement> {
        self.expect(Token::Word("requirement"))?;
        self.blanks();
        let at = self.at;
        let name = self.quoted("where the requirement is from")?;
        self.expect(Token::Word("says"))?;
        let says = self.quoted("what it says")?;
        let met = match self.next()? {
            (Token::Word("met"), _) => {
                self.expect(Token::Word("by"))?;
                Met::By(self.functions()?)
            }
            (Token::Word("not"), _) => {
                self.expect(Token::Word("met"))?;
                self.expect(Token::Word("because"))?;
                Met::Not(self.quoted("a reason")?)
            }
            (token, at) => {
                return error(at, format!("expected `met by` or `not met because`, not {token}"));
            }
        };
        match self.peek()? {
            (token, _) if starts_item(token) => Ok(Requirement { at, name, says, met }),
            (token, at) => error(at, format!("nothing can follow here, not even {token}")),
        }
    }

    /// Names of functions with commas between them. Brackets can hold commas
    /// too, but a line always ends a name.
    fn functions(&mut self) -> Result<Vec<String>> {
        let mut all: Vec<String> = vec![];
        loop {
            self.blanks();
            let at = self.at;
            let line = self.rest.lines().next().unwrap_or("");
            let line = &line[..line.find('#').unwrap_or(line.len())];
            let mut open = 0u32;
            let comma = line.char_indices().find(|(_, c)| {
                match c {
                    '<' | '(' | '[' => open += 1,
                    '>' | ')' | ']' => open = open.saturating_sub(1),
                    _ => {}
                }
                *c == ',' && open == 0
            });
            let end = comma.map_or(line.trim_end().len(), |(i, _)| i);
            let written = &line[..end];
            let name = written.trim_end_matches(',').trim();
            if name.is_empty() {
                return error(at, "expected the name of a function");
            }
            if all.iter().any(|other| other == name) {
                return error(at, format!("`{name}` is here twice"));
            }
            all.push(name.into());
            self.skip(end);
            if !written.ends_with(',') && !self.take(Token::Symbol(","))? {
                return Ok(all);
            }
        }
    }

    fn contract(&mut self) -> Result<Contract> {
        self.expect(Token::Word("contract"))?;
        let (function, at) = self.function_name()?;
        let params = self.params(true)?;
        let mut c = Contract {
            at,
            function,
            params,
            by: vec![],
            lets: vec![],
            requires: vec![],
            changes: vec![],
            cases: vec![],
            assumed: None,
        };
        loop {
            let (token, at) = self.peek()?;
            let Token::Word(word) = token else {
                if token == Token::End {
                    break;
                }
                return error(at, format!("expected a part of the contract, not {token}"));
            };
            let closed =
                matches!(c.cases.last(), Some(Case { when, .. }) if !matches!(when, When::If(_)));
            match word {
                _ if starts_item(token) => break,
                "by" if c.by.is_empty() && c.cases.is_empty() => {
                    self.next()?;
                    loop {
                        let (name, at) = self.name("a task")?;
                        if c.by.iter().any(|by| by.name == name) {
                            return error(at, format!("this names `{name}` twice"));
                        }
                        c.by.push(Name { at, name });
                        if !self.take(Token::Symbol(","))? {
                            break;
                        }
                    }
                }
                "let" if c.cases.is_empty() => c.lets.push(self.a_let()?),
                "requires" if c.cases.is_empty() => {
                    self.next()?;
                    c.requires.push(self.expr()?);
                }
                "changes" if c.cases.is_empty() => {
                    self.next()?;
                    c.changes.push(self.expr()?);
                    while self.take(Token::Symbol(","))? {
                        c.changes.push(self.expr()?);
                    }
                }
                "let" | "requires" | "changes" => {
                    return error(at, format!("`{word}` comes before the cases"));
                }
                "when" | "otherwise" | "returns" | "leaves" | "raises" | "unspecified" => {
                    if closed {
                        return error(at, "no case can follow this one, which covers the rest");
                    }
                    if c.cases.len() == limits::CASES {
                        return error(at, "this contract has too many cases");
                    }
                    let when = match word {
                        "when" => {
                            self.next()?;
                            let condition = self.expr()?;
                            self.expect(Token::Symbol(":"))?;
                            When::If(condition)
                        }
                        "otherwise" => {
                            self.next()?;
                            self.expect(Token::Symbol(":"))?;
                            if c.cases.is_empty() {
                                return error(at, "`otherwise` needs a `when` before it");
                            }
                            When::Otherwise
                        }
                        _ if c.cases.is_empty() => When::Always,
                        _ => return error(at, format!("expected `when` before `{word}`")),
                    };
                    let outcome = self.outcome()?;
                    c.cases.push(Case { at, when, outcome });
                }
                "assumed" => {
                    self.next()?;
                    self.expect(Token::Word("because"))?;
                    let reason = self.quoted("a reason")?;
                    if c.assumed.replace(reason).is_some() {
                        return error(at, "there are two reasons to assume this contract");
                    }
                }
                _ if LATER.contains(&word) => {
                    return error(at, format!("`{word}` cannot be used yet"));
                }
                _ => return error(at, format!("expected a part of the contract, not `{word}`")),
            }
        }
        if c.cases.is_empty() {
            return error(c.at, "this contract does not say what the function does");
        }
        Ok(c)
    }

    fn outcome(&mut self) -> Result<Outcome> {
        match self.next()? {
            (Token::Word("returns"), _) => self.returned(),
            (Token::Word("leaves"), _) => Ok(Outcome::Leaves(self.expr()?)),
            (Token::Word("unspecified"), _) => Ok(Outcome::Unspecified),
            (Token::Word("raises"), _) => {
                let mut kind = self.name("an exception")?.0;
                while self.take(Token::Symbol("."))? {
                    kind = format!("{kind}.{}", self.name("an exception")?.0);
                }
                Ok(Outcome::Raises(kind))
            }
            (token, at) => {
                let message = "expected `returns`, `leaves`, `raises` or `unspecified`";
                error(at, format!("{message}, not {token}"))
            }
        }
    }

    /// `some r where …`, or a value. A value can start with something called
    /// `some`.
    fn returned(&mut self) -> Result<Outcome> {
        if self.peek()?.0 != Token::Word("some") {
            return Ok(Outcome::Returns(self.expr()?));
        }
        let before = (self.rest, self.at, self.read, self.used);
        self.next()?;
        if let (Token::Word(word), _) = self.peek()?
            && !RESERVED.contains(&word)
            && !matches!(word, "div" | "mod")
        {
            let (name, _) = self.name("the result")?;
            self.expect(Token::Word("where"))?;
            return Ok(Outcome::Such(name, self.expr()?));
        }
        (self.rest, self.at, self.read, self.used) = before;
        Ok(Outcome::Returns(self.expr()?))
    }

    fn quoted(&mut self, what: &str) -> Result<String> {
        self.blanks();
        let at = self.at;
        let text = self.rest.strip_prefix('"').and_then(|r| r.find('"').map(|n| &r[..n]));
        let Some(text) = text else { return error(at, format!("expected {what} in quotes")) };
        self.skip(text.len() + 2);
        let words: Vec<_> = text.split_whitespace().collect();
        if words.is_empty() {
            return error(at, format!("expected {what} between the quotes"));
        }
        Ok(words.join(" "))
    }

    // Expressions, from the loosest binding to the tightest

    fn expr(&mut self) -> Result<Expr> {
        self.nested(|p| p.chain("or", ExprKind::Or, |p| p.chain("and", ExprKind::And, Self::not)))
    }

    fn nested(&mut self, inner: impl FnOnce(&mut Self) -> Result<Expr>) -> Result<Expr> {
        self.depth += 1;
        if self.depth > limits::NESTING {
            return error(self.at, "this expression is nested too deeply");
        }
        let result = inner(self);
        self.depth -= 1;
        result
    }

    /// Joined in pairs, so that a long chain does not become a deep tree.
    fn chain(
        &mut self,
        word: &'static str,
        join: fn(Box<Expr>, Box<Expr>) -> ExprKind,
        part: impl Fn(&mut Self) -> Result<Expr>,
    ) -> Result<Expr> {
        let mut parts = vec![part(self)?];
        while self.take(Token::Word(word))? {
            parts.push(part(self)?);
        }
        while parts.len() > 1 {
            let mut joined = vec![];
            let mut rest = parts.into_iter();
            while let Some(a) = rest.next() {
                joined.push(match rest.next() {
                    Some(b) => Expr { at: a.at, kind: join(a.into(), b.into()) },
                    None => a,
                });
            }
            parts = joined;
        }
        Ok(parts.pop().expect("at least one"))
    }

    fn not(&mut self) -> Result<Expr> {
        let (token, at) = self.peek()?;
        if token != Token::Word("not") {
            return self.comparison();
        }
        self.next()?;
        let inner = self.nested(Self::not)?;
        Ok(Expr { at, kind: ExprKind::Not(inner.into()) })
    }

    fn comparison(&mut self) -> Result<Expr> {
        use Comparison::*;
        let first = self.sum()?;
        let mut rest: Vec<(Comparison, Expr)> = vec![];
        loop {
            let (token, at) = self.peek()?;
            let how = match token {
                Token::Symbol("==") => Equal,
                Token::Symbol("!=") => NotEqual,
                Token::Symbol("<") => Less,
                Token::Symbol("<=") => LessEqual,
                Token::Symbol(">") => Greater,
                Token::Symbol(">=") => GreaterEqual,
                Token::Symbol("=") => {
                    return error(at, "`=` defines a name; to compare, write `==`");
                }
                _ if rest.is_empty() => return Ok(first),
                _ => return Ok(Expr { at: first.at, kind: ExprKind::Compare(first.into(), rest) }),
            };
            // `a < b > c` and `a != b != c` do not mean what they seem to.
            let direction = |c: Comparison| match c {
                Less | LessEqual => Some(1),
                Greater | GreaterEqual => Some(2),
                Equal | NotEqual => None,
            };
            let clash = |earlier: Comparison| {
                how == NotEqual
                    || earlier == NotEqual
                    || direction(how).zip(direction(earlier)).is_some_and(|(a, b)| a != b)
            };
            if rest.iter().any(|(earlier, _)| clash(*earlier)) {
                return error(at, "these comparisons do not form a chain; join them with `and`");
            }
            self.next()?;
            rest.push((how, self.sum()?));
        }
    }

    fn sum(&mut self) -> Result<Expr> {
        let mut left = self.product()?;
        let mut length = 0;
        loop {
            let how = match self.peek()?.0 {
                Token::Symbol("+") => Arithmetic::Add,
                Token::Symbol("-") => Arithmetic::Subtract,
                _ => return Ok(left),
            };
            let at = self.next()?.1;
            self.long(&mut length, at)?;
            let right = self.product()?;
            let start = left.at;
            left = Expr { at: start, kind: ExprKind::Calculate(how, left.into(), right.into()) };
        }
    }

    /// Sums and products are joined from the left, so a long one is deep.
    fn long(&self, length: &mut u32, at: Place) -> Result<()> {
        *length += 1;
        if *length > limits::NESTING { error(at, "this calculation is too long") } else { Ok(()) }
    }

    fn product(&mut self) -> Result<Expr> {
        let mut left = self.negation()?;
        let mut length = 0;
        loop {
            let how = match self.peek()?.0 {
                Token::Symbol("*") => Arithmetic::Multiply,
                Token::Word("div") => Arithmetic::Divide,
                Token::Word("mod") => Arithmetic::Remainder,
                _ => return Ok(left),
            };
            let at = self.next()?.1;
            self.long(&mut length, at)?;
            let right = self.negation()?;
            let start = left.at;
            left = Expr { at: start, kind: ExprKind::Calculate(how, left.into(), right.into()) };
        }
    }

    /// `for 0 <= k < n`, after the value to add up.
    fn a_sum(&mut self, at: Place) -> Result<ExprKind> {
        self.expect(Token::Word("of"))?;
        let value = self.expr()?;
        self.expect(Token::Word("for"))?;
        let range = self.nested(Self::comparison)?;
        let form = || error(at, "a sum ends with its range, such as `for 0 <= k < n`");
        let ExprKind::Compare(low, rest) = range.kind else { return form() };
        let Ok([(first, middle), (second, high)]) = <[_; 2]>::try_from(rest) else {
            return form();
        };
        let ExprKind::Name(name) = middle.kind else { return form() };
        let reaches = |how| match how {
            Comparison::Less => Some(false),
            Comparison::LessEqual => Some(true),
            _ => None,
        };
        let (Some(from_low), Some(to_high)) = (reaches(first), reaches(second)) else {
            return form();
        };
        Ok(ExprKind::Sum(Box::new(Sum { value, low: *low, from_low, to_high, name, high })))
    }

    fn negation(&mut self) -> Result<Expr> {
        let (token, at) = self.peek()?;
        if token != Token::Symbol("-") {
            return self.power();
        }
        self.next()?;
        let inner = self.nested(Self::negation)?;
        Ok(Expr { at, kind: ExprKind::Negate(inner.into()) })
    }

    fn power(&mut self) -> Result<Expr> {
        let base = self.primary()?;
        if !self.take(Token::Symbol("^"))? {
            return Ok(base);
        }
        let exponent = self.primary()?;
        if self.peek()?.0 == Token::Symbol("^") {
            return error(self.at, "use parentheses to say which `^` comes first");
        }
        let at = base.at;
        let kind = ExprKind::Calculate(Arithmetic::Power, base.into(), exponent.into());
        Ok(Expr { at, kind })
    }

    fn primary(&mut self) -> Result<Expr> {
        let (token, at) = self.next()?;
        let kind = match token {
            Token::Number(digits) => {
                ExprKind::Number(digits.parse::<BigInt>().expect("decimal digits"))
            }
            Token::Word("true") => ExprKind::Bool(true),
            Token::Word("false") => ExprKind::Bool(false),
            Token::Word(word) if LATER.contains(&word) => {
                return error(at, format!("`{word}` cannot be used yet"));
            }
            Token::Word("not") => return error(at, "put `not` in parentheses here"),
            Token::Word("old") => ExprKind::Old(self.name("a parameter")?.0),
            Token::Word("if") => {
                let condition = self.expr()?;
                self.expect(Token::Word("then"))?;
                let then = self.expr()?;
                self.expect(Token::Word("else"))?;
                ExprKind::If(condition.into(), then.into(), self.expr()?.into())
            }
            Token::Word("sum") if self.peek()?.0 == Token::Word("of") => {
                self.nested(|p| Ok(Expr { at, kind: p.a_sum(at)? }))?.kind
            }
            Token::Word(word) if !RESERVED.contains(&word) => {
                if self.peek()?.0 == Token::Symbol("(") {
                    self.next()?;
                    let mut args = vec![];
                    if !self.take(Token::Symbol(")"))? {
                        loop {
                            args.push(self.expr()?);
                            match self.next()? {
                                (Token::Symbol(","), _) => {}
                                (Token::Symbol(")"), _) => break,
                                (token, at) => {
                                    return error(at, format!("expected `,` or `)`, not {token}"));
                                }
                            }
                        }
                    }
                    ExprKind::Call(word.into(), args)
                } else {
                    ExprKind::Name(word.into())
                }
            }
            Token::Symbol("(") => {
                let inner = self.expr()?;
                self.expect(Token::Symbol(")"))?;
                inner.kind
            }
            other => return error(at, format!("expected a value, not {other}")),
        };
        let mut result = Expr { at, kind };
        let mut length = 0;
        loop {
            match self.peek()?.0 {
                Token::Symbol(".") => {}
                Token::Symbol("[") => {
                    let open = self.next()?.1;
                    self.long(&mut length, open)?;
                    let index = self.expr()?;
                    let kind = match self.take(Token::Symbol(".."))? {
                        true => {
                            let to = self.expr()?;
                            ExprKind::Slice(result.into(), index.into(), to.into())
                        }
                        false => ExprKind::Element(result.into(), index.into()),
                    };
                    self.expect(Token::Symbol("]"))?;
                    result = Expr { at, kind };
                    continue;
                }
                _ => return Ok(result),
            }
            let dot = self.next()?.1;
            self.long(&mut length, dot)?;
            // A field can have any name, even one with a meaning here.
            let field = match self.next()? {
                (Token::Word(word), _) => word.to_string(),
                (token, at) => return error(at, format!("expected a field, not {token}")),
            };
            result = Expr { at, kind: ExprKind::Field(result.into(), field) };
        }
    }
}

/// `uint32` and the like: whether it has a sign, and its width.
pub(crate) fn fixed_width(name: &str) -> Option<(bool, u32)> {
    let (signed, digits) = match name.strip_prefix("uint") {
        Some(digits) => (false, digits),
        None => (true, name.strip_prefix("int")?),
    };
    let plain = digits.bytes().all(|b| b.is_ascii_digit()) && !digits.starts_with('0');
    let width = digits.parse().ok().filter(|w| plain && (1..=1024).contains(w))?;
    Some((signed, width))
}
