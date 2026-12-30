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
    pub invariant: Option<(&'static str, u64)>,
    pub family: Option<(String, u64)>,
    pub call: Option<CallFailure>,
    pub modular: bool,
    pub condition: usize,
    pub cause: &'static str,
    pub inputs: BTreeMap<String, String>,
    pub observations: BTreeMap<String, Vec<String>>,
    pub acquire_order: Vec<String>,
    pub result: String,
    pub exit_line: usize,
    pub actions: Vec<(String, String)>,
}

#[derive(Debug)]
pub struct InconclusiveProof {
    pub(crate) unproved_program: String,
    pub family: Option<(String, u64)>,
    pub procedure: String,
    pub phase: &'static str,
    pub query: usize,
    pub claim: Option<usize>,
    pub last_claim: Option<usize>,
    pub first_condition: Option<usize>,
    pub last_condition: Option<usize>,
    pub refinement: bool,
    pub condition: Option<usize>,
    pub requirements: Option<usize>,
    pub call: Option<usize>,
    pub callee: Option<String>,
    pub strategy: &'static str,
    pub timeout_ms: u32,
    pub reason_unknown: Option<String>,
}

fn family_json(family: &Option<(String, u64)>) -> String {
    match family {
        Some((binder, index)) => format!(
            r#","family":{{"binder":{},"index":{index}}}"#,
            quoted(binder)
        ),
        None => String::new(),
    }
}

impl InconclusiveProof {
    /// The original context through the first UNKNOWN, including any entry check.
    /// This is deliberately separate from the verified proof snapshots.
    pub fn diagnostic_smt2(&self) -> String {
        let body = &self.unproved_program;
        format!(
            "; AID UNKNOWN diagnostic only. This file authorizes no build.\n\
             ; procedure {} phase {} query {} timeout_ms {}\n{}",
            self.procedure, self.phase, self.query, self.timeout_ms, body
        )
    }

    fn json(&self) -> String {
        let mut out = format!(
            r#"{{"status":"unknown","procedure":{},"phase":{},"query":{},"strategy":{},"timeout_ms":{}"#,
            quoted(&self.procedure),
            quoted(self.phase),
            self.query,
            quoted(self.strategy),
            self.timeout_ms
        );
        for (key, value) in [
            ("claim", self.claim),
            ("last_claim", self.last_claim),
            ("first_condition", self.first_condition),
            ("last_condition", self.last_condition),
            ("condition", self.condition),
            ("requirements", self.requirements),
            ("call", self.call),
        ] {
            if let Some(n) = value {
                write!(out, r#","{key}":{n}"#).unwrap();
            }
        }
        if self.refinement {
            out.push_str(r#","refinement":true"#);
        }
        out.push_str(&family_json(&self.family));
        if let Some(name) = &self.callee {
            write!(out, r#","callee":{}"#, quoted(name)).unwrap();
        }
        if let Some(reason) = &self.reason_unknown {
            write!(out, r#","reason_unknown":{}"#, quoted(reason)).unwrap();
        }
        out.push('}');
        out
    }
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
    pub proof: Option<Box<InconclusiveProof>>,
    pub replacement: Option<String>,
    pub hint: Option<String>,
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

pub(crate) fn quoted(s: &str) -> String {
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

fn position<'a>(default: &'a str, sources: &'a [(usize, String)], line: usize) -> (&'a str, usize) {
    sources
        .iter()
        .rev()
        .find(|(start, _)| *start <= line)
        .map_or((default, line), |(start, name)| {
            (name.as_str(), line - start + 1)
        })
}

impl Counterexample {
    fn json(&self, path: &str, sources: &[(usize, String)]) -> String {
        let history = if self.observations.is_empty() {
            String::new()
        } else {
            let words = |values: &[String]| {
                values
                    .iter()
                    .map(|v| quoted(v))
                    .collect::<Vec<_>>()
                    .join(",")
            };
            let rows = self
                .observations
                .iter()
                .map(|(name, values)| format!("{}:[{}]", quoted(name), words(values)))
                .collect::<Vec<_>>()
                .join(",");
            format!(
                r#","observations":{{{rows}}},"acquire_order":[{}]"#,
                words(&self.acquire_order)
            )
        };
        let inputs = self
            .inputs
            .iter()
            .map(|(key, value)| format!("{}:{}", quoted(key), quoted(value)))
            .collect::<Vec<_>>()
            .join(",");
        if let Some((phase, iteration)) = self.invariant {
            let family = family_json(&self.family);
            return format!(
                r#"{{"phase":"{phase}","condition":{},"cause":{},"inputs":{{{inputs}}},"iteration":"{iteration}","modular":true{family}}}"#,
                self.condition,
                quoted(self.cause)
            );
        }
        if let Some(call) = &self.call {
            let (file, line) = position(path, sources, call.requirement_line);
            let site = if sources.is_empty() {
                String::new()
            } else {
                format!(r#","requirement_file":{}"#, quoted(file))
            };
            let args = call
                .arguments
                .iter()
                .map(|(k, v)| format!("{}:{}", quoted(k), quoted(v)))
                .collect::<Vec<_>>()
                .join(",");
            return format!(
                r#"{{"condition":{},"cause":{},"inputs":{{{inputs}}}{history},"callee":{},"requirement_line":{line}{site},"arguments":{{{args}}}}}"#,
                self.condition,
                quoted(self.cause),
                quoted(&call.callee)
            );
        }
        let family = family_json(&self.family);
        let extra = if self.modular {
            r#","modular":true"#
        } else {
            ""
        };
        let (file, line) = position(path, sources, self.exit_line);
        let site = if sources.is_empty() {
            String::new()
        } else {
            format!(r#","exit_file":{}"#, quoted(file))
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
            r#"{{"condition":{}{family},"cause":{},"result":{},"exit_line":{line}{site},"inputs":{{{inputs}}}{history},"actions":[{actions}]{extra}}}"#,
            self.condition,
            quoted(self.cause),
            quoted(&self.result)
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
        self.json_sources(path, &[])
    }

    pub fn json_sources(&self, path: &str, sources: &[(usize, String)]) -> String {
        let (file, line) = position(path, sources, self.line);
        let main = location(line, self.column, self.end_column, &self.message);
        let notes = self
            .notes
            .iter()
            .map(|n| {
                let (name, line) = position(path, sources, n.line);
                let site = if sources.is_empty() {
                    String::new()
                } else {
                    format!(r#","file":{}"#, quoted(name))
                };
                format!(
                    "{{{}{site}}}",
                    location(line, n.column, n.end_column, &n.message)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let mut out = format!(
            r#"{{"file":{},"code":{},{main},"notes":[{notes}]"#,
            quoted(file),
            quoted(self.code)
        );
        if let Some(text) = self.hint.as_deref().or_else(|| explain(self.code)) {
            write!(out, r#","help":{}"#, quoted(text)).unwrap();
        }
        if let Some(text) = &self.replacement {
            write!(out, r#","replacement":{}"#, quoted(text)).unwrap();
        }
        if let Some(m) = &self.counterexample {
            write!(out, r#","counterexample":{}"#, m.json(path, sources)).unwrap();
        }
        if let Some(proof) = &self.proof {
            write!(out, r#","proof":{}"#, proof.json()).unwrap();
        }
        out.push('}');
        out
    }

    pub fn text(&self, path: &str, source: &str) -> String {
        self.text_sources(path, source, &[])
    }
    pub fn text_sources(&self, path: &str, source: &str, sources: &[(usize, String)]) -> String {
        let lines: Vec<_> = source.split('\n').collect();
        let show = |line: usize, col: usize, end: usize, message: &str| {
            let raw = lines.get(line - 1).copied().unwrap_or_default();
            let (path, line) = position(path, sources, line);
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
        if let Some(text) = self.hint.as_deref().or_else(|| explain(self.code)) {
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
