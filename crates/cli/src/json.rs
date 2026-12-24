//! The little JSON that adapters exchange with us, which does not need numbers.

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    /// Kept as written.
    Number(String),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

/// Adapters are not trusted to stay within reason.
const DEPTH: usize = 32;

impl Json {
    pub fn parse(text: &str) -> Result<Json, String> {
        let mut parser = Parser { text, at: 0 };
        let value = parser.value(0)?;
        parser.space();
        if parser.at < text.len() { Err(parser.wrong()) } else { Ok(value) }
    }

    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn str(&self) -> Option<&str> {
        match self {
            Json::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(values) => Some(values),
            _ => None,
        }
    }
}

struct Parser<'a> {
    text: &'a str,
    at: usize,
}

impl Parser<'_> {
    fn wrong(&self) -> String {
        format!("this is not JSON, at byte {}", self.at)
    }

    fn rest(&self) -> &str {
        &self.text[self.at..]
    }

    fn space(&mut self) {
        self.at +=
            self.rest().len() - self.rest().trim_start_matches([' ', '\t', '\r', '\n']).len();
    }

    /// Skips white space and then the word, if it is there.
    fn take(&mut self, word: &str) -> bool {
        self.space();
        let found = self.rest().starts_with(word);
        self.at += if found { word.len() } else { 0 };
        found
    }

    fn value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > DEPTH {
            return Err("the JSON nests too deeply".into());
        }
        for (word, value) in
            [("null", Json::Null), ("true", Json::Bool(true)), ("false", Json::Bool(false))]
        {
            if self.take(word) {
                return Ok(value);
            }
        }
        if self.take("[") {
            let mut values = vec![];
            while !self.take("]") {
                if !values.is_empty() && !self.take(",") {
                    return Err(self.wrong());
                }
                values.push(self.value(depth + 1)?);
            }
            return Ok(Json::Array(values));
        }
        if self.take("{") {
            let mut fields = vec![];
            while !self.take("}") {
                if !fields.is_empty() && !self.take(",") {
                    return Err(self.wrong());
                }
                self.space();
                let key = self.string()?;
                if !self.take(":") {
                    return Err(self.wrong());
                }
                fields.push((key, self.value(depth + 1)?));
            }
            return Ok(Json::Object(fields));
        }
        if self.rest().starts_with('"') {
            return self.string().map(Json::String);
        }
        let digits = |c: char| c.is_ascii_digit() || matches!(c, '-' | '+' | '.' | 'e' | 'E');
        let end = self.rest().find(|c| !digits(c)).unwrap_or(self.rest().len());
        if end == 0 {
            return Err(self.wrong());
        }
        let number = self.rest()[..end].to_string();
        self.at += end;
        Ok(Json::Number(number))
    }

    fn string(&mut self) -> Result<String, String> {
        if !self.rest().starts_with('"') {
            return Err(self.wrong());
        }
        self.at += 1;
        let mut result = String::new();
        loop {
            let c = self.rest().chars().next().ok_or_else(|| self.wrong())?;
            self.at += c.len_utf8();
            match c {
                '"' => return Ok(result),
                '\\' => {
                    let escaped = self.rest().chars().next().ok_or_else(|| self.wrong())?;
                    self.at += escaped.len_utf8();
                    result.push(match escaped {
                        '"' | '\\' | '/' => escaped,
                        'n' => '\n',
                        't' => '\t',
                        'r' => '\r',
                        'b' => '\u{8}',
                        'f' => '\u{c}',
                        'u' => self.unicode()?,
                        _ => return Err(self.wrong()),
                    });
                }
                c if c.is_control() => return Err(self.wrong()),
                c => result.push(c),
            }
        }
    }

    fn unicode(&mut self) -> Result<char, String> {
        let first = self.unit()?;
        let pair = [
            first,
            if (0xd800..0xdc00).contains(&first) && self.rest().starts_with("\\u") {
                self.at += 2;
                self.unit()?
            } else {
                0
            },
        ];
        let units = if pair[1] == 0 { &pair[..1] } else { &pair[..] };
        let mut decoded = char::decode_utf16(units.iter().copied());
        decoded.next().and_then(Result::ok).ok_or_else(|| self.wrong())
    }

    fn unit(&mut self) -> Result<u16, String> {
        let digits = self.rest().get(..4).ok_or_else(|| self.wrong())?;
        let unit = u16::from_str_radix(digits, 16).map_err(|_| self.wrong())?;
        self.at += 4;
        Ok(unit)
    }
}

impl fmt::Display for Json {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Json::Null => write!(f, "null"),
            Json::Bool(b) => write!(f, "{b}"),
            Json::Number(n) => write!(f, "{n}"),
            Json::String(s) => {
                write!(f, "\"")?;
                for c in s.chars() {
                    match c {
                        '"' | '\\' => write!(f, "\\{c}")?,
                        c if c.is_control() => write!(f, "\\u{:04x}", c as u32)?,
                        c => write!(f, "{c}")?,
                    }
                }
                write!(f, "\"")
            }
            Json::Array(values) => {
                write!(f, "[")?;
                for (i, value) in values.iter().enumerate() {
                    write!(f, "{}{value}", if i == 0 { "" } else { ", " })?;
                }
                write!(f, "]")
            }
            Json::Object(fields) => {
                write!(f, "{{")?;
                for (i, (key, value)) in fields.iter().enumerate() {
                    let key = Json::String(key.clone());
                    write!(f, "{}{key}: {value}", if i == 0 { "" } else { ", " })?;
                }
                write!(f, "}}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_what_it_writes() {
        let text = r#"{"a": ["1", true, null, -2.5e3], "b\"\\": {"c": "\u000a"}, "d": []}"#;
        let value = Json::parse(text).unwrap();
        assert_eq!(value.to_string(), text);
        assert_eq!(value.get("b\"\\").unwrap().get("c").unwrap().str(), Some("\n"));
        assert_eq!(Json::parse(r#""\ud83d\ude00é""#).unwrap().str(), Some("😀é"));
    }

    #[test]
    fn rejects_what_is_not_json() {
        for text in [
            "",
            "{",
            "[1,]",
            "[1 2]",
            "{\"a\" 1}",
            "\"\\x\"",
            "\"",
            "\"\\ud800\"",
            "1 2",
            "\"\\u12é\"",
        ] {
            assert!(Json::parse(text).is_err(), "{text}");
        }
        assert!(Json::parse(&"[".repeat(100_000)).is_err());
    }
}
