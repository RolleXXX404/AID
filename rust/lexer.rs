//! Streaming lexer. Identifiers and numbers are ASCII, comments may use UTF-8.
use crate::{Diagnostic, Result};

#[derive(Clone, Copy, Debug)]
pub struct Token<'s> {
    pub text: &'s str,
    pub line: usize,
    pub column: usize,
}

impl Token<'_> {
    pub fn end_column(self) -> usize {
        self.column
            + if self.text == "<eof>" {
                0
            } else {
                self.text.chars().count()
            }
    }

    pub fn error(self, code: &'static str, message: impl Into<String>) -> Box<Diagnostic> {
        Box::new(Diagnostic {
            line: self.line,
            column: self.column,
            end_column: self.end_column(),
            code,
            message: message.into(),
            notes: Vec::new(),
            counterexample: None,
            proof: None,
            replacement: None,
            hint: None,
        })
    }

    pub fn number(self) -> Result<u64> {
        if !self.text.as_bytes()[0].is_ascii_digit() {
            return Err(self.error("E02", "expected unsigned literal"));
        }
        let digits = self.text.replace('_', "");
        if digits.len() > 66 {
            return Err(self.error("E10", "literal too long"));
        }
        let parsed = match digits.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16),
            None => digits.parse(),
        };
        parsed.map_err(|_| self.error("E10", "literal exceeds u64"))
    }
}

#[derive(Clone)]
pub struct Lexer<'s> {
    prepared: Option<&'s [crate::namespaces::Word]>,
    rest: &'s str,
    line: usize,
    column: usize,
}

fn number_len(bytes: &[u8]) -> usize {
    let hex = bytes.starts_with(b"0x") && bytes.get(2).is_some_and(u8::is_ascii_hexdigit);
    let mut end = if hex { 3 } else { 1 };
    let digit = |b: &u8| {
        if hex {
            b.is_ascii_hexdigit()
        } else {
            b.is_ascii_digit()
        }
    };
    while let Some(c) = bytes.get(end) {
        if digit(c) {
            end += 1;
        } else if *c == b'_' && bytes.get(end + 1).is_some_and(digit) {
            end += 2;
        } else {
            break;
        }
    }
    if hex {
        return end;
    }
    let tail = |mut pos: usize| {
        while let Some(&next) = bytes.get(pos) {
            if next.is_ascii_digit() {
                pos += 1;
            } else if next == b'_' && bytes.get(pos + 1).is_some_and(u8::is_ascii_digit) {
                pos += 2;
            } else {
                break;
            }
        }
        pos
    };
    if bytes.get(end) == Some(&b'.') && bytes.get(end + 1).is_some_and(u8::is_ascii_digit) {
        end = tail(end + 2);
    }
    if matches!(bytes.get(end), Some(b'e' | b'E')) {
        let exponent = end + 1 + usize::from(matches!(bytes.get(end + 1), Some(b'+' | b'-')));
        if bytes.get(exponent).is_some_and(u8::is_ascii_digit) {
            end = tail(exponent + 1);
        }
    }
    end
}

impl<'s> Lexer<'s> {
    pub fn new(source: &'s str) -> Self {
        Self {
            prepared: None,
            rest: source,
            line: 1,
            column: 1,
        }
    }

    pub fn prepared(words: &'s [crate::namespaces::Word]) -> Self {
        Self {
            prepared: Some(words),
            ..Self::new("")
        }
    }

    pub fn next_token(&mut self) -> Result<Token<'s>> {
        if let Some((word, rest)) = self.prepared.and_then(|words| words.split_first()) {
            self.prepared = Some(rest);
            return Ok(Token {
                text: &word.text,
                line: word.line,
                column: word.column,
            });
        }
        loop {
            let at = Token {
                text: "<eof>",
                line: self.line,
                column: self.column,
            };
            let b = self.rest.as_bytes();
            let Some(&first) = b.first() else {
                return Ok(at);
            };
            if self.rest.starts_with("//") {
                let end = self.rest.find(['\r', '\n']).unwrap_or(self.rest.len());
                self.column += self.rest[..end].chars().count();
                self.rest = &self.rest[end..];
                continue;
            }
            if matches!(first, b' ' | b'\t' | b'\r' | b'\n') {
                if matches!(first, b'\r' | b'\n') {
                    self.line += 1;
                    self.column = 1;
                } else {
                    self.column += 1;
                }
                let len = if b.starts_with(b"\r\n") { 2 } else { 1 };
                self.rest = &self.rest[len..];
                continue;
            }
            let len = if first.is_ascii_alphabetic() || first == b'_' {
                b.iter()
                    .take_while(|&&c| c.is_ascii_alphanumeric() || c == b'_')
                    .count()
            } else if first.is_ascii_digit() {
                number_len(b)
            } else if matches!(
                b.get(..2),
                Some(
                    b"::"
                        | b"->"
                        | b"=>"
                        | b"&&"
                        | b"||"
                        | b"=="
                        | b"!="
                        | b"<="
                        | b">="
                        | b"<<"
                        | b">>"
                        | b".."
                        | b"+%"
                        | b"-%"
                        | b"*%"
                )
            ) {
                2
            } else if b"[]{}(),;.:=<>+*/%&|^!-".contains(&first) {
                1
            } else {
                let c = self.rest.chars().next().unwrap();
                let invalid = Token {
                    text: &self.rest[..c.len_utf8()],
                    ..at
                };
                return Err(invalid.error("E01", format!("unexpected character {c:?}")));
            };
            let (text, rest) = self.rest.split_at(len);
            self.column += len;
            self.rest = rest;
            return Ok(Token { text, ..at });
        }
    }
}
