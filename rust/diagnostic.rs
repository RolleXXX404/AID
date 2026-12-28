//! Diagnostics use half-open, one-based source columns. Integers in a model
//! remain decimal strings even in JSON to keep all 64 bits in editor clients.
use crate::lexer::Token;
use std::collections::BTreeMap;
use std::fmt::{self, Write as _};

#[derive(Debug)]
pub struct Note {
    pub line: usize,
    pub column: usize,
    pub end_column: usize,
    pub message: String,
}

#[derive(Debug)]
pub struct CallFailure {
    pub callee: String,
    pub requirement_line: usize,
    pub arguments: BTreeMap<String, String>,
}

#[derive(Debug)]
pub struct Counterexample {
    pub call: Option<CallFailure>,
    pub modular: bool,
    pub condition: usize,
    pub cause: &'static str,
    pub inputs: BTreeMap<String, String>,
    pub result: String,
    pub exit_line: usize,
    pub actions: Vec<(String, String)>,
}

#[derive(Debug)]
pub struct Diagnostic {
    pub line: usize,
    pub column: usize,
    pub end_column: usize,
    pub code: &'static str,
    pub message: String,
    pub notes: Vec<Note>,
    pub counterexample: Option<Counterexample>,
    pub replacement: Option<String>,
}

pub fn explain(code: &str) -> Option<&'static str> {
    include_str!("../diagnostic-help.txt")
        .lines()
        .filter_map(|line| line.split_once(' '))
        .find_map(|(id, text)| (code == id).then_some(text))
}

fn nearby(a: &str, b: &str) -> bool {
    if a.len().abs_diff(b.len()) > 1 {
        return false;
    }
    if a.eq_ignore_ascii_case(b) {
        return true;
    }
    let (a, b) = if a.len() <= b.len() {
        (a.as_bytes(), b.as_bytes())
    } else {
        (b.as_bytes(), a.as_bytes())
    };
    let first = a.iter().zip(b).position(|(x, y)| x != y).unwrap_or(a.len());
    if a.len() < b.len() {
        return a[first..] == b[first + 1..];
    }
    a[first + 1..] == b[first + 1..]
        || (first + 1 < a.len()
            && a[first] == b[first + 1]
            && b[first] == a[first + 1]
            && a[first + 2..] == b[first + 2..])
}

fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            '\u{00}'..='\u{1f}' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

fn location(line: usize, column: usize, end: usize, text: &str) -> String {
    format!(
        r#""line":{line},"column":{column},"end_column":{end},"message":{}"#,
        quoted(text)
    )
}

impl Counterexample {
    fn json(&self) -> String {
        let inputs = self
            .inputs
            .iter()
            .map(|(key, value)| format!("{}:{}", quoted(key), quoted(value)))
            .collect::<Vec<_>>()
            .join(",");
        if let Some(call) = &self.call {
            let args = call
                .arguments
                .iter()
                .map(|(k, v)| format!("{}:{}", quoted(k), quoted(v)))
                .collect::<Vec<_>>()
                .join(",");
            return format!(
                r#"{{"condition":{},"cause":{},"inputs":{{{inputs}}},"callee":{},"requirement_line":{},"arguments":{{{args}}}}}"#,
                self.condition,
                quoted(self.cause),
                quoted(&call.callee),
                call.requirement_line
            );
        }
        let extra = if self.modular {
            r#","modular":true"#
        } else {
            ""
        };
        let actions = self
            .actions
            .iter()
            .map(|(action, resource)| {
                format!(
                    r#"{{"action":{},"resource":{}}}"#,
                    quoted(action),
                    quoted(resource)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"condition":{},"cause":{},"result":{},"exit_line":{},"inputs":{{{inputs}}},"actions":[{actions}]{extra}}}"#,
            self.condition,
            quoted(self.cause),
            quoted(&self.result),
            self.exit_line
        )
    }
}

fn expand_tabs(line: &str) -> String {
    let mut out = String::new();
    let mut columns = 0;
    for c in line.chars() {
        if c == '\t' {
            let count = 4 - columns % 4;
            out.push_str(&" ".repeat(count));
            columns += count;
        } else {
            out.push(c);
            columns += 1;
        }
    }
    out
}

impl Diagnostic {
    pub(crate) fn note(
        mut self: Box<Self>,
        token: Token<'_>,
        message: impl Into<String>,
    ) -> Box<Self> {
        self.notes.push(Note {
            line: token.line,
            column: token.column,
            end_column: token.end_column(),
            message: message.into(),
        });
        self
    }

    pub(crate) fn suggest<'s>(
        mut self: Box<Self>,
        text: &str,
        names: impl Iterator<Item = &'s str>,
    ) -> Box<Self> {
        let mut choices = names.filter(|s| nearby(s, text));
        if let Some(first) = choices.next()
            && choices.next().is_none()
        {
            self.replacement = Some(first.to_string());
        }
        self
    }

    /// JSON for CLI and editor integrations. No arithmetic uses JSON floats.
    pub fn json(&self, path: &str) -> String {
        let main = location(self.line, self.column, self.end_column, &self.message);
        let notes = self
            .notes
            .iter()
            .map(|n| {
                format!(
                    "{{{}}}",
                    location(n.line, n.column, n.end_column, &n.message)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let mut out = format!(
            r#"{{"file":{},"code":{},{main},"notes":[{notes}]"#,
            quoted(path),
            quoted(self.code)
        );
        if let Some(text) = explain(self.code) {
            write!(out, r#","help":{}"#, quoted(text)).unwrap();
        }
        if let Some(text) = &self.replacement {
            write!(out, r#","replacement":{}"#, quoted(text)).unwrap();
        }
        if let Some(m) = &self.counterexample {
            write!(out, r#","counterexample":{}"#, m.json()).unwrap();
        }
        out.push('}');
        out
    }

    pub fn text(&self, path: &str, source: &str) -> String {
        let lines: Vec<_> = source.split('\n').collect();
        let show = |line: usize, col: usize, end: usize, message: &str| {
            let raw = lines.get(line - 1).copied().unwrap_or_default();
            let prefix: String = raw.chars().take(col - 1).collect();
            let pad = " ".repeat(expand_tabs(&prefix).chars().count());
            let caret = "^".repeat((end - col).max(1));
            format!(
                "{path}:{line}:{col}: {message}\n  {}\n  {pad}{caret}",
                expand_tabs(raw)
            )
        };
        let mut out = show(
            self.line,
            self.column,
            self.end_column,
            &format!("{}: {}", self.code, self.message),
        );
        for n in &self.notes {
            out.push('\n');
            out.push_str(&show(
                n.line,
                n.column,
                n.end_column,
                &format!("note: {}", n.message),
            ));
        }
        if let Some(text) = &self.replacement {
            write!(out, "\ndid you mean '{text}'?").unwrap();
        }
        if let Some(text) = explain(self.code) {
            write!(out, "\nhelp: {text}").unwrap();
        }
        out
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "{}:{}: {}: {}",
            self.line, self.column, self.code, self.message
        )
    }
}
impl std::error::Error for Diagnostic {}
