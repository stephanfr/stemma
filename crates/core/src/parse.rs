//! The text form, read.
//!
//! Text can come from anyone, so nesting is limited while parsing, before a
//! deep tree exists.

use crate::ast::*;
use crate::ops::Op;
use crate::print::RESERVED;
use crate::{Error, FORMAT_VERSION, limits};

type Result<T> = std::result::Result<T, Error>;

/// Longest first, so that `==>` is not read as `==`.
const SYMBOLS: &[&str] = &[
    "==>", "==", "!=", "<=", ">=", "&&", "||", "++", ":=", "<", ">", "!", "+", "-", "*", "=", "(",
    ")", "{", "}", "[", "]", ",", ":", ".", "@",
];

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Word(String),
    Number(String),
    Text(String),
    Symbol(&'static str),
    End,
}

struct Spanned {
    token: Token,
    line: u32,
    column: u32,
}

/// Parses a package without validating it.
pub fn parse(text: &str) -> Result<Package> {
    if text.len() > limits::PACKAGE_BYTES {
        return Err(Error::Syntax { line: 1, column: 1, message: "the file is too large".into() });
    }
    Parser { tokens: lex(text)?, at: 0, depth: 0, height: 0 }.package()
}

fn lex(text: &str) -> Result<Vec<Spanned>> {
    let mut tokens = Vec::new();
    let (mut rest, mut line, mut column) = (text, 1u32, 1u32);
    loop {
        let blank = rest.len() - rest.trim_start().len();
        let skip = match rest.starts_with("//") {
            true => rest.find('\n').unwrap_or(rest.len()),
            false => blank,
        };
        if skip > 0 {
            for c in rest[..skip].chars() {
                (line, column) = if c == '\n' { (line + 1, 1) } else { (line, column + 1) };
            }
            rest = &rest[skip..];
            continue;
        }
        let fail = |message: &str| Err(Error::Syntax { line, column, message: message.into() });
        let Some(first) = rest.chars().next() else {
            tokens.push(Spanned { token: Token::End, line, column });
            return Ok(tokens);
        };
        let run = |accept: fn(char) -> bool| rest.find(|c| !accept(c)).unwrap_or(rest.len());
        let (token, length) = if first.is_ascii_alphabetic() || first == '_' {
            let n = run(|c| c.is_ascii_alphanumeric() || c == '_');
            (Token::Word(rest[..n].into()), n)
        } else if first.is_ascii_digit() {
            let n = run(|c| c.is_ascii_digit());
            if n > limits::DIGITS {
                return fail("this number is too long");
            }
            if n > 1 && first == '0' {
                return fail("a number cannot start with 0");
            }
            (Token::Number(rest[..n].into()), n)
        } else if first == '"' {
            match quoted(rest) {
                Some((text, n)) => (Token::Text(text), n),
                None => return fail("this string is not closed, or has a wrong escape"),
            }
        } else if let Some(symbol) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
            (Token::Symbol(symbol), symbol.len())
        } else {
            return fail("unexpected character");
        };
        tokens.push(Spanned { token, line, column });
        column += rest[..length].chars().count() as u32;
        rest = &rest[length..];
    }
}

/// Reads a quoted string at the start of `text`, and says how long it is.
fn quoted(text: &str) -> Option<(String, usize)> {
    let mut result = String::new();
    let mut chars = text.char_indices().skip(1);
    while let Some((at, c)) = chars.next() {
        match c {
            '"' => return Some((result, at + 1)),
            '\\' => match chars.next()?.1 {
                c @ ('"' | '\\') => result.push(c),
                'n' => result.push('\n'),
                'u' => {
                    if chars.next()?.1 != '{' {
                        return None;
                    }
                    let mut code = 0u32;
                    loop {
                        match chars.next()?.1 {
                            '}' => break,
                            c => code = code.checked_mul(16)?.checked_add(c.to_digit(16)?)?,
                        }
                    }
                    result.push(char::from_u32(code)?);
                }
                _ => return None,
            },
            '\n' => return None,
            c => result.push(c),
        }
    }
    None
}

struct Parser {
    tokens: Vec<Spanned>,
    at: usize,
    /// Calls to `nested` that are open at the moment.
    depth: usize,
    /// Height of the expression that was parsed last.
    height: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.at].token
    }

    /// The token after the next one.
    fn peek_second(&self) -> &Token {
        &self.tokens[(self.at + 1).min(self.tokens.len() - 1)].token
    }

    fn next(&mut self) -> Token {
        let token = self.peek().clone();
        if self.at + 1 < self.tokens.len() {
            self.at += 1;
        }
        token
    }

    fn fail<T>(&self, message: impl Into<String>) -> Result<T> {
        let Spanned { line, column, .. } = self.tokens[self.at];
        Err(Error::Syntax { line, column, message: message.into() })
    }

    fn is(&self, symbol: &str) -> bool {
        matches!(self.peek(), Token::Symbol(s) if *s == symbol)
    }

    fn is_word(&self, word: &str) -> bool {
        matches!(self.peek(), Token::Word(w) if w == word)
    }

    /// Takes the symbol if it comes next.
    fn take(&mut self, symbol: &str) -> bool {
        let found = self.is(symbol);
        if found {
            self.next();
        }
        found
    }

    fn take_word(&mut self, word: &str) -> bool {
        let found = self.is_word(word);
        if found {
            self.next();
        }
        found
    }

    fn expect(&mut self, symbol: &str) -> Result<()> {
        match self.take(symbol) {
            true => Ok(()),
            false => self.fail(format!("expected `{symbol}`")),
        }
    }

    fn expect_word(&mut self, word: &str) -> Result<()> {
        match self.take_word(word) {
            true => Ok(()),
            false => self.fail(format!("expected `{word}`")),
        }
    }

    /// Takes whichever of these words comes next.
    fn one_of<T: Copy>(&mut self, choices: &[(&str, T)]) -> Result<T> {
        for (word, value) in choices {
            if self.take_word(word) {
                return Ok(*value);
            }
        }
        let words: Vec<_> = choices.iter().map(|(word, _)| format!("`{word}`")).collect();
        self.fail(format!("expected {}", words.join(" or ")))
    }

    fn text(&mut self) -> Result<String> {
        match self.peek() {
            Token::Text(_) => match self.next() {
                Token::Text(text) => Ok(text),
                _ => unreachable!(),
            },
            _ => self.fail("expected a string in quotes"),
        }
    }

    fn name(&mut self) -> Result<String> {
        match self.peek() {
            Token::Word(word) if RESERVED.contains(&word.as_str()) => self
                .fail(format!("`{word}` is a reserved word; put it in quotes to use it as a name")),
            Token::Word(word) => {
                let word = word.clone();
                self.next();
                Ok(word)
            }
            Token::Text(_) => self.text(),
            _ => self.fail("expected a name"),
        }
    }

    /// A name with dots and hyphens in it, such as `cpp.signed-overflow`.
    fn dotted(&mut self) -> Result<String> {
        if let Token::Text(_) = self.peek() {
            return self.text();
        }
        let mut result = self.name()?;
        while let Token::Symbol(separator @ ("." | "-")) = *self.peek() {
            self.next();
            let Token::Word(word) = self.peek() else { return self.fail("expected a word") };
            result = format!("{result}{separator}{word}");
            self.next();
        }
        Ok(result)
    }

    fn number<T: std::str::FromStr>(&mut self) -> Result<T> {
        let Token::Number(digits) = self.peek() else { return self.fail("expected a number") };
        match digits.parse() {
            Ok(value) => {
                self.next();
                Ok(value)
            }
            Err(_) => self.fail("this number is too large"),
        }
    }

    fn hex(&mut self) -> Result<Vec<u8>> {
        let start = self.at;
        let text = self.text()?;
        let digit = |c: u8| (c as char).to_digit(16).filter(|_| !c.is_ascii_uppercase());
        let bytes: Option<Vec<u8>> = text
            .as_bytes()
            .chunks(2)
            .map(|pair| Some((digit(pair[0])? * 16 + digit(*pair.get(1)?)?) as u8))
            .collect();
        bytes.ok_or(()).or_else(|()| {
            self.at = start;
            self.fail("expected pairs of lowercase hexadecimal digits")
        })
    }

    fn hash(&mut self) -> Result<Hash> {
        let start = self.at;
        self.hex()?.try_into().or_else(|_| {
            self.at = start;
            self.fail("expected a SHA-256 hash of 64 hexadecimal digits")
        })
    }

    /// Items separated by commas, up to `close`, which is taken too.
    fn list<T>(&mut self, close: &str, item: fn(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut items = Vec::new();
        if self.take(close) {
            return Ok(items);
        }
        loop {
            items.push(item(self)?);
            if self.take(close) {
                return Ok(items);
            }
            self.expect(",")?;
        }
    }

    /// One or more items separated by commas.
    fn some<T>(&mut self, item: fn(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.take(",") {
            items.push(item(self)?);
        }
        Ok(items)
    }

    fn package(mut self) -> Result<Package> {
        let mut k = Package {
            header: self.header()?,
            checks: vec![],
            types: vec![],
            symbols: vec![],
            globals: vec![],
            declarations: vec![],
            programs: vec![],
            source_map: vec![],
            gaps: vec![],
        };
        loop {
            let Token::Word(word) = self.peek() else {
                return match self.peek() {
                    Token::End => Ok(k),
                    _ => self.fail("expected a part of a package, such as `program`"),
                };
            };
            match word.clone().as_str() {
                "check" => {
                    self.next();
                    k.checks.push(Check { id: self.dotted()?, description: self.text()? });
                }
                "record" | "object" => k.types.push(self.type_def()?),
                "symbol" => k.symbols.push(self.symbol()?),
                "global" => k.globals.push(self.global()?),
                "declare" => k.declarations.push(self.declaration()?),
                "program" => k.programs.push(self.program()?),
                "source" => {
                    self.next();
                    self.position_in_list(k.source_map.len())?;
                    let location = self.location()?;
                    let synthesized = self.take_word("synthesized");
                    k.source_map.push(SourceEntry { location, synthesized });
                }
                "gap" => {
                    self.next();
                    self.position_in_list(k.gaps.len())?;
                    let (reason, explanation) = (self.dotted()?, self.text()?);
                    self.expect_word("at")?;
                    let location = self.location()?;
                    self.expect_word("symbol")?;
                    let symbol = self.text()?;
                    let instance = match self.take_word("program") {
                        true => Some(self.text()?),
                        false => None,
                    };
                    k.gaps.push(Gap { reason, explanation, location, symbol, instance });
                }
                _ => return self.fail("expected a part of a package, such as `program`"),
            }
        }
    }

    /// The number written before a list entry must be its position.
    fn position_in_list(&mut self, before: usize) -> Result<()> {
        let start = self.at;
        if self.number::<usize>()? != before + 1 {
            self.at = start;
            return self.fail(format!("expected {}: entries are numbered in order", before + 1));
        }
        Ok(())
    }

    fn header(&mut self) -> Result<Header> {
        self.expect_word("core")?;
        let start = self.at;
        let format_version = self.number()?;
        if format_version != FORMAT_VERSION {
            self.at = start;
            return self.fail(format!("format version {format_version} is not supported"));
        }
        self.expect_word("adapter")?;
        let (adapter_name, adapter_version) = (self.text()?, self.text()?);
        self.expect_word("language")?;
        let language = self.text()?;
        self.expect_word("target")?;
        let target = self.text()?;
        let byte_order = self.one_of(&[("little", ByteOrder::Little), ("big", ByteOrder::Big)])?;
        self.expect_word("pointer")?;
        let pointer_width = self.number()?;
        self.expect_word("revision")?;
        let revision = self.text()?;
        self.expect_word("config")?;
        let build_config_hash = self.hash()?;
        self.expect("{")?;
        let mut build_config = Vec::new();
        while !self.take("}") {
            let key = self.text()?;
            self.expect("=")?;
            build_config.push((key, self.text()?));
        }
        Ok(Header {
            format_version,
            adapter_name,
            adapter_version,
            language,
            target,
            byte_order,
            pointer_width,
            build_config,
            build_config_hash,
            revision,
        })
    }

    fn type_def(&mut self) -> Result<TypeDef> {
        let is_object = self.one_of(&[("object", true), ("record", false)])?;
        let (name, source_name) = (self.name()?, self.text()?);
        let layout = match self.take_word("size") {
            false => None,
            true => {
                let size = self.number()?;
                self.expect_word("align")?;
                Some(Layout { size, align: self.number()? })
            }
        };
        self.expect("{")?;
        let mut fields = Vec::new();
        while !self.take("}") {
            let name = self.name()?;
            self.expect(":")?;
            let ty = self.ty()?;
            // A number follows, unless this is the next field, called `offset`.
            let offset = match self.peek_second() {
                Token::Number(_) => {
                    self.expect_word("offset")?;
                    Some(self.number()?)
                }
                _ => None,
            };
            fields.push(Field { name, ty, offset });
        }
        Ok(TypeDef { name, source_name, is_object, layout, fields })
    }

    fn symbol(&mut self) -> Result<Symbol> {
        self.expect_word("symbol")?;
        let id = self.text()?;
        let kind = self.one_of(&[
            ("function", SymbolKind::Function),
            ("type", SymbolKind::Type),
            ("field", SymbolKind::Field),
            ("global", SymbolKind::Global),
            ("loop", SymbolKind::Loop),
        ])?;
        let name = self.text()?;
        let owner = match self.is_word("in") {
            true => {
                self.next();
                Some(self.text()?)
            }
            false => None,
        };
        self.expect_word("signature")?;
        let signature = self.text()?;
        self.expect_word("at")?;
        let location = self.location()?;
        self.expect_word("hash")?;
        Ok(Symbol { id, kind, name, signature, location, source_hash: self.hash()?, owner })
    }

    fn global(&mut self) -> Result<Global> {
        self.expect_word("global")?;
        let (name, source_type) = (self.name()?, self.text()?);
        self.expect_word("size")?;
        let size = self.number()?;
        self.expect_word("align")?;
        let align = self.number()?;
        let constant = match self.take_word("constant") {
            true => Some(self.hex()?),
            false => None,
        };
        Ok(Global { name, source_type, size, align, constant })
    }

    fn declaration(&mut self) -> Result<Declaration> {
        self.expect_word("declare")?;
        let instance = self.text()?;
        self.expect_word("symbol")?;
        let symbol = self.text()?;
        self.expect("(")?;
        let params = self.list(")", Self::ty)?;
        self.expect_word("returns")?;
        let returns = self.ty()?;
        let raises = match self.take_word("raises") {
            true => self.some(Self::raise)?,
            false => vec![],
        };
        Ok(Declaration { instance, symbol, params, returns, raises })
    }

    fn location(&mut self) -> Result<Location> {
        let file = self.text()?;
        let begin = self.position()?;
        self.expect("-")?;
        Ok(Location { file, begin, end: self.position()? })
    }

    fn position(&mut self) -> Result<Position> {
        let line = self.number()?;
        self.expect(":")?;
        Ok(Position { line, column: self.number()? })
    }

    fn raise(&mut self) -> Result<Raise> {
        let kind = self.dotted()?;
        let payload = match self.take("(") {
            false => Type::Unit,
            true => {
                let payload = self.ty()?;
                self.expect(")")?;
                payload
            }
        };
        Ok(Raise { kind, payload })
    }

    fn ty(&mut self) -> Result<Type> {
        self.ty_at(0)
    }

    fn ty_at(&mut self, depth: usize) -> Result<Type> {
        if depth > limits::TYPE_DEPTH {
            return self.fail("this type is nested too deeply");
        }
        if self.take("{") {
            self.expect("}")?;
            return Ok(Type::Unit);
        }
        let Token::Word(word) = self.peek().clone() else { return self.fail("expected a type") };
        let size = |prefix| {
            let digits: &str = word.strip_prefix(prefix)?;
            let plain = !digits.starts_with('0') && digits.bytes().all(|b| b.is_ascii_digit());
            plain.then(|| digits.parse().ok())?
        };
        let result = match word.as_str() {
            "bool" => Type::Bool,
            "int" => Type::Int,
            "ptr" => Type::Ptr,
            "ref" => Type::Ref,
            "rec" => {
                self.next();
                return Ok(Type::Rec(self.name()?));
            }
            "seq" => {
                self.next();
                self.expect("<")?;
                let element = self.ty_at(depth + 1)?;
                self.expect(">")?;
                return Ok(Type::Seq(Box::new(element)));
            }
            _ => match (size("bv"), size("mem")) {
                (Some(width), _) => Type::Bv(width),
                (_, Some(bytes)) => Type::Mem(bytes),
                _ => return self.fail("expected a type"),
            },
        };
        self.next();
        Ok(result)
    }

    fn variable(&mut self) -> Result<Variable> {
        let name = self.name()?;
        self.expect(":")?;
        let ty = self.ty()?;
        let source_name = match self.take_word("as") {
            true => Some(self.text()?),
            false => None,
        };
        let refers = match self.take_word("to") {
            true => {
                let what = match (self.take_word("place"), self.take_word("result")) {
                    (true, _) => Referred::Place,
                    (_, true) => Referred::Result,
                    _ => Referred::Object,
                };
                Some(Refers { ty: self.ty()?, what })
            }
            false => None,
        };
        Ok(Variable { name, ty, source_name, refers })
    }

    fn program(&mut self) -> Result<Program> {
        self.expect_word("program")?;
        let instance = self.text()?;
        self.expect_word("symbol")?;
        let symbol = self.text()?;
        self.expect("{")?;
        let view = match self.take_word("view") {
            true => self.one_of(&[("safety", View::Safety), ("contract", View::Contract)])?,
            false => View::Both,
        };
        let build_hash = match self.take_word("build") {
            true => Some(self.hash()?),
            false => None,
        };
        let params = match self.take_word("params") {
            true => self.some(Self::variable)?,
            false => vec![],
        };
        self.expect_word("returns")?;
        let returns = self.ty()?;
        self.expect_word("raises")?;
        let raises = match self.take_word("none") {
            true => vec![],
            false => self.some(Self::raise)?,
        };
        let locals = match self.take_word("locals") {
            true => self.some(Self::variable)?,
            false => vec![],
        };
        let mut blocks = Vec::new();
        while !self.take("}") {
            blocks.push(self.block()?);
        }
        Ok(Program { instance, symbol, view, build_hash, params, returns, raises, locals, blocks })
    }

    fn block(&mut self) -> Result<Block> {
        self.expect_word("block")?;
        let name = self.name()?;
        let loop_id = match self.take_word("loop") {
            true => Some(self.text()?),
            false => None,
        };
        self.expect(":")?;
        let mut statements = Vec::new();
        loop {
            if let Some(kind) = self.ending()? {
                let ending = Ending { source: self.source()?, kind };
                return Ok(Block { name, loop_id, statements, ending });
            }
            let kind = self.statement()?;
            statements.push(Statement { source: self.source()?, kind });
        }
    }

    fn source(&mut self) -> Result<u32> {
        self.expect("@")?;
        self.number()
    }

    /// Parses a block ending, or returns `None` if a statement comes next.
    fn ending(&mut self) -> Result<Option<EndingKind>> {
        let kind = if self.take_word("goto") {
            EndingKind::Goto(self.name()?)
        } else if self.take_word("if") {
            let condition = self.expr()?;
            self.expect_word("then")?;
            let then = self.name()?;
            self.expect_word("else")?;
            EndingKind::If { condition, then, otherwise: self.name()? }
        } else if self.take_word("switch") {
            let value = self.expr()?;
            self.expect("{")?;
            let mut cases = Vec::new();
            while !self.take_word("else") {
                let value = self.number()?;
                self.expect(":")?;
                cases.push((value, self.name()?));
                self.expect(",")?;
            }
            self.expect(":")?;
            let otherwise = self.name()?;
            self.expect("}")?;
            EndingKind::Switch { value, cases, otherwise }
        } else if self.take_word("return") {
            EndingKind::Return(self.expr()?)
        } else if self.take_word("raise") {
            let kind = self.text()?;
            self.expect(",")?;
            EndingKind::Raise { kind, payload: self.expr()? }
        } else if self.take_word("unreachable") {
            self.expect_word("check")?;
            EndingKind::Unreachable { check: self.dotted()? }
        } else {
            return Ok(None);
        };
        Ok(Some(kind))
    }

    fn statement(&mut self) -> Result<StatementKind> {
        if self.take_word("havoc") {
            return Ok(StatementKind::Havoc { target: self.name()? });
        }
        if self.take_word("assert") {
            let condition = self.expr()?;
            self.expect_word("check")?;
            return Ok(StatementKind::Assert { condition, check: self.dotted()? });
        }
        if self.take_word("assume") {
            let condition = self.expr()?;
            self.expect_word("reason")?;
            let start = self.at;
            let reason = match self.dotted()?.as_str() {
                "type-range" => AssumeReason::TypeRange,
                "abi" => AssumeReason::Abi,
                "allocation" => AssumeReason::Allocation,
                _ => {
                    self.at = start;
                    return self.fail("expected `type-range`, `abi` or `allocation`");
                }
            };
            return Ok(StatementKind::Assume { condition, reason });
        }
        if self.is_word("call") {
            return self.call(None);
        }
        if self.take_word("store") {
            let ty = self.ty()?;
            self.expect(",")?;
            let pointer = self.expr()?;
            self.expect(",")?;
            return Ok(StatementKind::Store { ty, pointer, value: self.expr()? });
        }
        if self.take_word("copy") {
            let [destination, source, count] = self.three()?;
            return Ok(StatementKind::Copy { destination, source, count });
        }
        if self.take_word("fill") {
            let [destination, byte, count] = self.three()?;
            return Ok(StatementKind::Fill { destination, byte, count });
        }
        if self.take_word("free") {
            return Ok(StatementKind::Free { pointer: self.expr()? });
        }
        if self.take_word("set") {
            let (reference, object, field) = self.object_field()?;
            self.expect(":=")?;
            return Ok(StatementKind::Set { reference, object, field, value: self.expr()? });
        }
        if self.take_word("gap") {
            return Ok(StatementKind::Gap { gap: self.number()? });
        }
        if self.take_word("atomic") {
            return self.atomic(None);
        }

        let target = self.name()?;
        self.expect(":=")?;
        if self.is_word("call") {
            return self.call(Some(target));
        }
        if self.take_word("load") {
            let ty = self.ty()?;
            self.expect(",")?;
            return Ok(StatementKind::Load { target, ty, pointer: self.expr()? });
        }
        if self.take_word("atomic") {
            return self.atomic(Some(target));
        }
        if self.take_word("alloc") {
            let size = self.expr()?;
            self.expect(",")?;
            let align = self.number()?;
            self.expect(",")?;
            let kind = self.one_of(&[
                ("stack", RegionKind::Stack),
                ("heap", RegionKind::Heap),
                ("global", RegionKind::Global),
            ])?;
            return Ok(StatementKind::Alloc { target, size, align, kind });
        }
        if self.take_word("get") {
            let (reference, object, field) = self.object_field()?;
            return Ok(StatementKind::Get { target, reference, object, field });
        }
        if self.take_word("new") {
            return Ok(StatementKind::New { target, object: self.name()? });
        }
        Ok(StatementKind::Assign { target, value: self.expr()? })
    }

    fn atomic(&mut self, target: Option<String>) -> Result<StatementKind> {
        let action = self.one_of(&Action::ALL)?;
        let order = self.one_of(&Order::ALL)?;
        let failure = match self.take_word("else") {
            true => Some(self.one_of(&Order::ALL)?),
            false => None,
        };
        let ty = self.ty()?;
        self.expect(",")?;
        let pointer = self.expr()?;
        let mut args = vec![];
        for _ in 0..action.args() {
            self.expect(",")?;
            args.push(self.expr()?);
        }
        let atomic = Atomic { target, action, order, failure, ty, pointer, args };
        Ok(StatementKind::Atomic(Box::new(atomic)))
    }

    fn three(&mut self) -> Result<[Expr; 3]> {
        let first = self.expr()?;
        self.expect(",")?;
        let second = self.expr()?;
        self.expect(",")?;
        Ok([first, second, self.expr()?])
    }

    fn call(&mut self, target: Option<String>) -> Result<StatementKind> {
        self.expect_word("call")?;
        let callee = match self.take_word("indirect") {
            false => Callee::Direct(self.text()?),
            true if self.take("(") => {
                let pointer = self.expr()?;
                self.expect(")")?;
                Callee::Indirect(pointer)
            }
            true => Callee::Indirect(Expr::Var(self.name()?)),
        };
        self.expect("(")?;
        let args = self.exprs(")", Self::expr)?;
        let raises_to = match self.take_word("raises") {
            false => None,
            true => {
                self.expect_word("to")?;
                Some(self.name()?)
            }
        };
        Ok(StatementKind::Call { target, callee, args, raises_to })
    }

    /// `r.f in Object`, where `r` may be any expression.
    fn object_field(&mut self) -> Result<(Expr, String, String)> {
        let start = self.at;
        match self.nested(Self::postfix)? {
            Expr::Field { record, field } => {
                self.expect_word("in")?;
                Ok((*record, self.name()?, field))
            }
            _ => {
                self.at = start;
                self.fail("expected a reference and a field, such as `r.f`")
            }
        }
    }

    fn expr(&mut self) -> Result<Expr> {
        self.infix(0)
    }

    /// Runs `parse` one level deeper. One level of the tree takes up to two
    /// levels here, because of parentheses.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth > 2 * limits::EXPR_DEPTH {
            return self.fail("this expression is nested too deeply");
        }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    /// An expression whose infix operators all bind tighter than `above`.
    fn infix(&mut self, above: u8) -> Result<Expr> {
        self.nested(|parser| {
            let mut left = parser.prefix()?;
            let mut comparison = false;
            loop {
                let Token::Symbol(symbol) = *parser.peek() else { return Ok(left) };
                let Some((op, level)) = Op::infix(symbol) else { return Ok(left) };
                if level <= above {
                    return Ok(left);
                }
                // `a == b == c` and `a < b < c` do not mean what they look like.
                if comparison && level == 4 {
                    return parser.fail("comparisons cannot be chained; use parentheses");
                }
                comparison = level == 4;
                parser.next();
                let left_height = parser.height;
                // `==>` groups to the right, everything else to the left.
                let right = parser.infix(if op == Op::Implies { level - 1 } else { level })?;
                parser.built_on(left_height.max(parser.height))?;
                left = Expr::Op { op, index: vec![], args: vec![left, right] };
            }
        })
    }

    /// Notes that an expression was built on top of others, the highest of
    /// which has the given height. A chain such as `a + b + c` grows this way
    /// without any recursion in the parser.
    fn built_on(&mut self, height: usize) -> Result<()> {
        self.height = height + 1;
        match self.height > limits::EXPR_DEPTH {
            true => self.fail("this expression is too deep; split it into several assignments"),
            false => Ok(()),
        }
    }

    /// Like `list`, for expressions or things that end with one. Afterwards,
    /// `height` is that of the highest item.
    fn exprs<T>(&mut self, close: &str, item: fn(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let (mut items, mut highest) = (Vec::new(), 0);
        while !self.take(close) {
            if !items.is_empty() {
                self.expect(",")?;
            }
            items.push(item(self)?);
            highest = highest.max(self.height);
        }
        self.height = highest;
        Ok(items)
    }

    fn prefix(&mut self) -> Result<Expr> {
        if self.take("!") {
            let arg = self.nested(Self::prefix)?;
            self.built_on(self.height)?;
            return Ok(Expr::Op { op: Op::Not, index: vec![], args: vec![arg] });
        }
        self.postfix()
    }

    fn postfix(&mut self) -> Result<Expr> {
        let mut result = self.primary()?;
        loop {
            if self.take(".") {
                self.built_on(self.height)?;
                result = Expr::Field { record: Box::new(result), field: self.name()? };
            } else if self.take_word("with") {
                let record_height = self.height;
                self.expect("{")?;
                let field = self.name()?;
                self.expect(":")?;
                let value = Box::new(self.expr()?);
                self.expect("}")?;
                self.built_on(record_height.max(self.height))?;
                result = Expr::With { record: Box::new(result), field, value };
            } else {
                return Ok(result);
            }
        }
    }

    fn primary(&mut self) -> Result<Expr> {
        self.height = 1;
        if self.take("(") {
            let inner = self.expr()?;
            self.expect(")")?;
            return Ok(inner);
        }
        if self.take("{") {
            self.expect("}")?;
            return Ok(Expr::Unit);
        }
        if self.take("-") {
            let value: BigInt = self.number()?;
            return match value == BigInt::ZERO {
                true => self.fail("write 0 instead of -0"),
                false => Ok(Expr::Int(-value)),
            };
        }
        if let Token::Number(_) = self.peek() {
            let value: BigUint = self.number()?;
            if !self.take(":") {
                return Ok(Expr::Int(value.into()));
            }
            return match self.ty()? {
                Type::Bv(width) => Ok(Expr::Bv { width, value }),
                _ => self.fail("expected a fixed-width type before this"),
            };
        }
        if self.take_word("true") {
            return Ok(Expr::Bool(true));
        }
        if self.take_word("false") {
            return Ok(Expr::Bool(false));
        }
        if self.take_word("null") {
            self.expect(":")?;
            return self.one_of(&[("ptr", true), ("ref", false)]).map(|is_ptr| match is_ptr {
                true => Expr::NullPtr,
                false => Expr::NullRef,
            });
        }
        if self.is_word("seq") {
            let Type::Seq(element) = self.ty()? else { unreachable!("`seq` starts this type") };
            self.expect("[")?;
            let items = self.exprs("]", Self::expr)?;
            self.built_on(self.height)?;
            return Ok(Expr::Seq { element: *element, items });
        }
        if self.take_word("rec") {
            let name = self.name()?;
            self.expect("{")?;
            let fields = self.exprs("}", |parser| {
                let field = parser.name()?;
                parser.expect(":")?;
                Ok((field, parser.expr()?))
            })?;
            self.built_on(self.height)?;
            return Ok(Expr::Record { name, fields });
        }
        if let Token::Word(word) = self.peek()
            && matches!(self.peek_second(), Token::Symbol("(" | "<"))
        {
            let word = word.clone();
            if *self.peek_second() == Token::Symbol("(") {
                return self.application(&word);
            }
            // `zext<64>(x)` applies an operator, but `n < 64` compares.
            if Op::from_name(&word).is_some_and(|op| op.indexes() > 0) {
                return self.application(&word);
            }
        }
        Ok(Expr::Var(self.name()?))
    }

    /// `op(args)` or `op<indexes>(args)`.
    fn application(&mut self, word: &str) -> Result<Expr> {
        match word {
            "global" => {
                self.next();
                self.expect("(")?;
                let name = self.name()?;
                self.expect(")")?;
                return Ok(Expr::Global(name));
            }
            "raised_kind" => {
                self.next();
                self.expect("(")?;
                self.expect(")")?;
                self.expect("==")?;
                return Ok(Expr::RaisedIs(self.text()?));
            }
            "raised_value" => {
                self.next();
                self.expect("(")?;
                let kind = self.text()?;
                self.expect(")")?;
                return Ok(Expr::RaisedValue(kind));
            }
            _ => {}
        }
        let Some(op) = Op::from_name(word) else {
            return self.fail(format!("there is no operation called `{word}`"));
        };
        let start = self.at;
        self.next();
        let index = match self.take("<") {
            true => self.list(">", Self::number)?,
            false => vec![],
        };
        self.expect("(")?;
        let args = self.exprs(")", Self::expr)?;
        self.built_on(self.height)?;
        if index.len() != op.indexes() || args.len() != op.args() {
            self.at = start;
            return self.fail(format!("`{word}` has the wrong number of arguments"));
        }
        Ok(Expr::Op { op, index, args })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_lexer_knows_every_operator_and_prefers_the_longest() {
        for symbol in Op::ALL.iter().filter(|op| op.is_symbol()).map(|op| op.text()) {
            assert!(SYMBOLS.contains(&symbol), "{symbol}");
        }
        for (i, symbol) in SYMBOLS.iter().enumerate() {
            for earlier in &SYMBOLS[..i] {
                assert!(!symbol.starts_with(earlier), "{earlier} hides {symbol}");
            }
        }
    }
}
