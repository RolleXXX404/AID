//! Independent, finite reference for the experimental matrix language.
//!
//! Use slot numbers for bound variables and mixed-radix counters for rows.
//! The output is a law over individual words, not code from the Python scheduler.
use crate::{
    Result,
    lexer::{Lexer, Token},
    parser::reserved,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[path = "comparison.rs"]
mod comparison;
pub use comparison::{Comparison, compare, compare_chain};

type Range = (u64, u64);
type Scope<'a> = Vec<(&'a str, &'a str)>;

struct Param<'a> {
    name: &'a str,
    edit: bool,
    width: u32,
    axes: Vec<&'a str>,
    count: usize,
    bounds: Range,
}

enum Op {
    Word(u64),
    Load(usize, Vec<usize>),
    Binary,
    Fold(usize),
}

struct Term<'a> {
    at: Token<'a>,
    op: Op,
    height: usize,
    children: Vec<Term<'a>>,
}

struct Reader<'a> {
    words: Vec<Token<'a>>,
    next: usize,
    axes: BTreeMap<&'a str, usize>,
    params: Vec<Param<'a>>,
    positions: BTreeMap<&'a str, usize>,
    output: String,
    tests: usize,
    guards: Vec<Guard>,
}

struct Guard {
    code: u64,
    // Parameter, true for lower bounds, threshold.
    checks: Vec<(usize, bool, u64)>,
}

struct Checked<'a> {
    input: Reader<'a>,
    status: u32,
    equations: Vec<(usize, Term<'a>)>,
}

fn max_word(width: u32) -> u64 {
    u64::MAX >> (64 - width)
}

fn check_axis(at: Token<'_>, found: &str, want: &str) -> Result<()> {
    if found != want {
        return Err(at.error(
            "M04",
            format!("index {} has axis {found}, expected {want}", at.text),
        ));
    }
    Ok(())
}

impl<'a> Reader<'a> {
    fn peek(&self) -> Token<'a> {
        self.words[self.next]
    }

    fn take(&mut self) -> Result<Token<'a>> {
        let at = self.peek();
        if at.text == "<eof>" {
            return Err(at.error("M01", "unexpected end of matrix"));
        }
        self.next += 1;
        Ok(at)
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        let t = self.take()?;
        if t.text != text {
            return Err(t.error("M01", format!("expected {text}")));
        }
        Ok(())
    }

    fn consume(&mut self, text: &str) -> bool {
        if self.peek().text != text {
            return false;
        }
        self.next += 1;
        true
    }

    fn name(&mut self) -> Result<Token<'a>> {
        let t = self.take()?;
        let first = t.text.as_bytes()[0];
        if (!first.is_ascii_alphabetic() && first != b'_')
            || reserved(t.text)
            || matches!(
                t.text,
                "matrix"
                    | "Math"
                    | "min"
                    | "max"
                    | "sum"
                    | "write"
                    | "loan"
                    | "edit"
                    | "result"
                    | "old"
            )
        {
            return Err(t.error("M01", "expected identifier"));
        }
        if t.text.len() > 64 {
            return Err(t.error("M09", "identifier exceeds 64 characters"));
        }
        Ok(t)
    }

    fn axis(&mut self) -> Result<&'a str> {
        let t = self.name()?;
        if !self.axes.contains_key(t.text) {
            return Err(t.error("M02", "unknown axis"));
        }
        Ok(t.text)
    }

    fn width(&mut self) -> Result<u32> {
        let t = self.take()?;
        match t.text {
            "u32" => Ok(32),
            "u64" => Ok(64),
            _ => Err(t.error("M06", "expected u32 or u64")),
        }
    }

    fn literal(&mut self, width: u32) -> Result<u64> {
        let t = self.take()?;
        let value = t.number()?;
        if value > max_word(width) {
            return Err(t.error("M06", "literal out of range"));
        }
        Ok(value)
    }

    fn header(&mut self) -> Result<u32> {
        self.expect("matrix")?;
        let name = self.name()?.text;
        self.expect("<")?;
        let mut dims = String::new();
        loop {
            let at = self.name()?;
            if self.axes.contains_key(at.text) {
                return Err(at.error("M02", "duplicate axis"));
            }
            self.expect("=")?;
            let n = self.take()?.number()?;
            if !(1..=64).contains(&n) {
                return Err(at.error("M03", "invalid axis extent"));
            }
            self.axes.insert(at.text, n as usize);
            writeln!(dims, "axis {} {n}", at.text).unwrap();
            if !self.consume(",") {
                break;
            }
        }
        self.expect(">")?;
        self.expect("(")?;
        loop {
            let at = self.name()?;
            if self.positions.contains_key(at.text) {
                return Err(at.error("M02", "duplicate parameter"));
            }
            self.expect(":")?;
            let role = self.take()?;
            if !matches!(role.text, "loan" | "edit") {
                return Err(role.error("M05", "expected loan or edit"));
            }
            self.expect("view")?;
            self.expect("<")?;
            let width = self.width()?;
            self.expect(",")?;
            let mut axes = vec![self.axis()?];
            if self.consume(",") {
                axes.push(self.axis()?);
            }
            self.expect(">")?;
            let count = axes.iter().map(|name| self.axes[name]).product();
            if count > 64 {
                return Err(at.error("M03", "flattened row too large"));
            }
            self.positions.insert(at.text, self.params.len());
            self.params.push(Param {
                name: at.text,
                edit: role.text == "edit",
                width,
                axes,
                count,
                bounds: (0, max_word(width)),
            });
            if !self.consume(",") {
                break;
            }
        }
        self.expect(")")?;
        if self.params.iter().map(|v| v.count).sum::<usize>() > 256 {
            return Err(self.peek().error("M09", "too many parameter words"));
        }
        self.expect("->")?;
        let status = self.width()?;
        self.output = format!("matrix {name} {status}\n{dims}");
        for v in &self.params {
            writeln!(
                self.output,
                "view {} {} {} {}",
                v.name,
                if v.edit { "edit" } else { "loan" },
                v.width,
                v.axes.join(" ")
            )
            .unwrap();
        }
        self.effects()?;
        self.expect("{")?;
        while self.consume("guard") {
            self.guard(status)?;
        }
        Ok(status)
    }

    fn effects(&mut self) -> Result<()> {
        self.expect("uses")?;
        let start = self.peek();
        self.expect("[")?;
        let mut todo: BTreeSet<_> = self
            .params
            .iter()
            .map(|v| (if v.edit { "write" } else { "read" }, v.name))
            .collect();
        if !self.consume("]") {
            loop {
                let op = self.take()?;
                self.expect("(")?;
                let k = self.name()?;
                self.expect(")")?;
                if !todo.remove(&(op.text, k.text)) {
                    return Err(op.error("M05", "invalid effect"));
                }
                if !self.consume(",") {
                    break;
                }
            }
            self.expect("]")?;
        }
        if !todo.is_empty() {
            return Err(start.error("M05", "incomplete effects"));
        }
        Ok(())
    }

    fn guard(&mut self, width: u32) -> Result<()> {
        let mut terms = String::new();
        let mut checks = Vec::new();
        loop {
            let fun = self.take()?;
            let want = match fun.text {
                "min" => ">=",
                "max" => "<=",
                _ => return Err(fun.error("M01", "guard requires min or max")),
            };
            self.expect("(")?;
            let k = self.name()?;
            let idx = self.input(k)?;
            self.expect(")")?;
            let cmp = self.peek();
            self.expect(want)?;
            let n = self.literal(self.params[idx].width)?;
            let v = &mut self.params[idx];
            if want == ">=" {
                v.bounds.0 = v.bounds.0.max(n);
            } else {
                v.bounds.1 = v.bounds.1.min(n);
            }
            if v.bounds.0 > v.bounds.1 {
                return Err(cmp.error("M07", "inconsistent guards"));
            }
            self.tests += v.count;
            if self.tests > 256 {
                return Err(fun.error("M09", "too many expanded guard tests"));
            }
            write!(terms, " {} {want} {n}", v.name).unwrap();
            checks.push((idx, want == ">=", n));
            if !self.consume("&&") {
                break;
            }
        }
        self.expect("else")?;
        self.expect("return")?;
        let at = self.peek();
        let code = self.literal(width)?;
        if code == 0 {
            return Err(at.error("M08", "zero refusal code"));
        }
        self.expect(";")?;
        writeln!(self.output, "guard {code}{terms}").unwrap();
        self.guards.push(Guard { code, checks });
        Ok(())
    }

    fn input(&self, t: Token<'a>) -> Result<usize> {
        self.positions
            .get(t.text)
            .copied()
            .filter(|&i| !self.params[i].edit)
            .ok_or_else(|| t.error("M05", "expected a loan view"))
    }

    fn index(&mut self, scope: &mut Scope<'a>) -> Result<Token<'a>> {
        let at = self.name()?;
        if self.positions.contains_key(at.text) || scope.iter().any(|entry| entry.0 == at.text) {
            return Err(at.error("M02", "duplicate or shadowed index"));
        }
        self.expect(":")?;
        scope.push((at.text, self.axis()?));
        Ok(at)
    }

    fn term(
        &mut self,
        scope: &mut Scope<'a>,
        width: u32,
        depth: usize,
        level: u8,
    ) -> Result<Term<'a>> {
        let at = self.peek();
        if depth >= 32 {
            return Err(at.error("M09", "excess expression depth"));
        }
        let (op, children) = match at.text {
            "(" => {
                self.take()?;
                let group = self.term(scope, width, depth + 1, 1)?;
                self.expect(")")?;
                return self.tail(group, scope, width, depth, level);
            }
            "min" | "max" | "sum" => {
                self.take()?;
                self.expect("(")?;
                let item = if self.words.get(self.next + 1).is_some_and(|t| t.text == ":") {
                    self.index(scope)?;
                    let size = self.axes[scope.last().unwrap().1];
                    self.expect(",")?;
                    let term = self.term(scope, width, depth + 1, 1)?;
                    scope.pop();
                    (Op::Fold(size), vec![term])
                } else {
                    if at.text == "sum" {
                        return Err(at.error("M01", "expected bound index"));
                    }
                    let left = self.term(scope, width, depth + 1, 1)?;
                    self.expect(",")?;
                    let right = self.term(scope, width, depth + 1, 1)?;
                    (Op::Binary, vec![left, right])
                };
                self.expect(")")?;
                item
            }
            _ if at.text.as_bytes()[0].is_ascii_digit() => (Op::Word(self.literal(width)?), vec![]),
            _ => {
                let name = self.name()?;
                let i = self.input(name)?;
                if self.params[i].width != width {
                    return Err(name.error("M06", "incompatible word widths"));
                }
                self.expect("[")?;
                let mut slots = vec![];
                for want in self.params[i].axes.clone() {
                    if !slots.is_empty() {
                        self.expect(",")?;
                    }
                    let index = self.name()?;
                    let slot = scope
                        .iter()
                        .position(|v| v.0 == index.text)
                        .ok_or_else(|| index.error("M02", "unknown index"))?;
                    check_axis(index, scope[slot].1, want)?;
                    slots.push(slot);
                }
                self.expect("]")?;
                (Op::Load(i, slots), vec![])
            }
        };
        let height = children.iter().map(|t| t.height).max().unwrap_or(0) + 1;
        if height > 32 {
            return Err(at.error("M09", "excess expression height"));
        }
        self.tail(
            Term {
                op,
                at,
                height,
                children,
            },
            scope,
            width,
            depth,
            level,
        )
    }

    fn tail(
        &mut self,
        mut term: Term<'a>,
        scope: &mut Scope<'a>,
        width: u32,
        depth: usize,
        level: u8,
    ) -> Result<Term<'a>> {
        loop {
            let op = self.peek();
            let priority = match op.text {
                "+" | "-" => 1,
                "*" => 2,
                _ => 0,
            };
            if priority < level {
                return Ok(term);
            }
            self.take()?;
            let rhs = self.term(scope, width, depth + 1, priority + 1)?;
            let height = term.height.max(rhs.height) + 1;
            if height > 32 {
                return Err(op.error("M09", "excess expression height"));
            }
            term = Term {
                at: op,
                op: Op::Binary,
                height,
                children: vec![term, rhs],
            };
        }
    }

    fn parse(mut self) -> Result<Checked<'a>> {
        let width = self.header()?;
        self.expect("Math")?;
        self.expect("{")?;
        let mut pending: BTreeSet<_> = self
            .params
            .iter()
            .enumerate()
            .filter(|(_, v)| v.edit)
            .map(|(i, _)| i)
            .collect();
        let mut equations = Vec::new();
        while self.peek().text != "}" {
            let at = self.name()?;
            let pos = self
                .positions
                .get(at.text)
                .copied()
                .filter(|i| self.params[*i].edit)
                .ok_or_else(|| at.error("M05", "expected edit view"))?;
            if !pending.remove(&pos) {
                return Err(at.error("M08", "multiple definitions"));
            }
            let mut env = Vec::new();
            self.expect("[")?;
            for axis in self.params[pos].axes.clone() {
                if !env.is_empty() {
                    self.expect(",")?;
                }
                let binder = self.index(&mut env)?;
                check_axis(binder, env.last().unwrap().1, axis)?;
            }
            self.expect("]")?;
            self.expect("=")?;
            let rhs = self.term(&mut env, self.params[pos].width, 0, 1)?;
            self.expect(";")?;
            equations.push((pos, rhs));
        }
        if !pending.is_empty() || equations.is_empty() {
            return Err(self.peek().error("M08", "incomplete output"));
        }
        self.expect("}")?;
        self.expect("return")?;
        let at = self.peek();
        if self.literal(width)? != 0 {
            return Err(at.error("M08", "nonzero success code"));
        }
        self.expect(";")?;
        self.expect("}")?;
        if self.peek().text != "<eof>" {
            return Err(self.peek().error("M01", "trailing tokens"));
        }

        let mut work = 0;
        for (i, term) in &equations {
            let out = &self.params[*i];
            for index in 0..out.count {
                let mut rest = index;
                let mut slots = Vec::new();
                for a in out.axes.iter().rev() {
                    slots.push(rest % self.axes[a]);
                    rest /= self.axes[a];
                }
                slots.reverse();
                let mut row = String::new();
                let bounds = self.expand(term, &mut slots, out.width, &mut work, &mut row)?;
                writeln!(
                    self.output,
                    "cell {} {index} {} {}{row}",
                    out.name, bounds.0, bounds.1
                )
                .unwrap();
            }
        }
        writeln!(self.output, "work {work}").unwrap();
        Ok(Checked {
            input: self,
            status: width,
            equations,
        })
    }

    fn expand(
        &self,
        term: &Term<'a>,
        slots: &mut Vec<usize>,
        width: u32,
        work: &mut usize,
        row: &mut String,
    ) -> Result<Range> {
        *work += 1;
        if *work > 4096 {
            return Err(term.at.error("M09", "formula exceeds 4096 nodes"));
        }
        match &term.op {
            Op::Word(n) => {
                write!(row, " {n}").unwrap();
                Ok((*n, *n))
            }
            Op::Load(i, indices) => {
                let v = &self.params[*i];
                let mut offset = 0;
                for (axis, slot) in v.axes.iter().zip(indices) {
                    if slots[*slot] >= self.axes[axis] {
                        return Err(term.at.error("M03", "invalid subscript"));
                    }
                    offset = offset * self.axes[axis] + slots[*slot];
                }
                write!(row, " {}@{offset}", v.name).unwrap();
                Ok(v.bounds)
            }
            Op::Binary => {
                let left = self.expand(&term.children[0], slots, width, work, row)?;
                let right = self.expand(&term.children[1], slots, width, work, row)?;
                let op = term.at.text;
                write!(
                    row,
                    " {op}{}",
                    if matches!(op, "min" | "max") {
                        ":2"
                    } else {
                        ""
                    }
                )
                .unwrap();
                combine(term.at, width, left, right)
            }
            Op::Fold(n) => {
                let mut bounds = None;
                for i in 0..*n {
                    slots.push(i);
                    let value = self.expand(&term.children[0], slots, width, work, row)?;
                    slots.pop();
                    bounds = Some(match bounds {
                        None => value,
                        Some(left) => combine(term.at, width, left, value)?,
                    });
                }
                write!(row, " {}:{n}", term.at.text).unwrap();
                bounds.ok_or_else(|| term.at.error("M03", "empty reduction"))
            }
        }
    }
}

fn combine(t: Token<'_>, width: u32, (a, b): Range, (c, d): Range) -> Result<Range> {
    let error = || t.error("M07", format!("{} may exceed u{width}", t.text));
    let bounds = match t.text {
        "+" | "sum" => (
            a.checked_add(c).ok_or_else(error)?,
            b.checked_add(d).ok_or_else(error)?,
        ),
        "-" => (
            a.checked_sub(d).ok_or_else(error)?,
            b.checked_sub(c).ok_or_else(error)?,
        ),
        "*" => (
            a.checked_mul(c).ok_or_else(error)?,
            b.checked_mul(d).ok_or_else(error)?,
        ),
        "min" => (a.min(c), b.min(d)),
        "max" => (a.max(c), b.max(d)),
        _ => return Err(t.error("M01", "unexpected operation")),
    };
    if bounds.1 > max_word(width) {
        return Err(error());
    }
    Ok(bounds)
}

fn normalized(source: &str) -> Result<String> {
    if source.len() > 65536 {
        return Err(Token {
            line: 1,
            column: 1,
            text: "",
        }
        .error("M09", "matrix source exceeds 65536 bytes"));
    }
    Ok(source.replace("\r\n", "\n").replace('\r', "\n"))
}

fn checked(text: &str) -> Result<Checked<'_>> {
    let mut lexer = Lexer::new(text);
    let mut words = vec![];
    loop {
        let t = lexer.next_token()?;
        words.push(t);
        if t.text == "<eof>" {
            break;
        }
    }
    Reader {
        words,
        next: 0,
        params: vec![],
        positions: BTreeMap::new(),
        axes: BTreeMap::new(),
        output: String::new(),
        tests: 0,
        guards: Vec::new(),
    }
    .parse()
}

pub fn specification(source: &str) -> Result<String> {
    let text = normalized(source)?;
    Ok(checked(&text)?.input.output)
}

#[cfg(test)]
mod tests {
    use super::*;
    const TRANSFORM: &str = include_str!("cases/transform.aid");

    #[test]
    fn bounded_dot_and_nominal_axes() {
        let text = specification(TRANSFORM).unwrap();
        assert!(text.contains("cell y 2 0 195075 x@0 w@2 * x@1 w@5 * x@2 w@8 * sum:3\n"));
        assert!(text.ends_with("work 30\n"));
        let error = specification(&TRANSFORM.replace("w[s,d]", "w[d,s]")).unwrap_err();
        assert_eq!((error.code, error.line, error.column), ("M04", 10, 40));
    }

    #[test]
    fn rectangular_transpose_and_multiple_results() {
        let tr = specification(include_str!("cases/transpose.aid")).unwrap();
        let indices: Vec<_> = tr
            .lines()
            .filter(|l| l.starts_with("cell "))
            .map(|l| l.split(' ').next_back().unwrap())
            .collect();
        assert_eq!(
            indices,
            ["src@0", "src@3", "src@1", "src@4", "src@2", "src@5"]
        );
        let extrema = specification(include_str!("cases/extrema.aid")).unwrap();
        for word in [" min:4\n", " max:4\n", " sum:4\n"] {
            assert_eq!(extrema.matches(word).count(), 3);
        }
    }

    #[test]
    fn no_partial_results_or_implicit_widening() {
        for (old, new, code) in [
            ("Dst=3", "Dst=0", "M03"),
            ("w: loan", "w: edit", "M05"),
            ("read(w), ", "", "M05"),
            ("edit view<u32", "edit view<u64", "M06"),
            ("w[s,d]", "y[d]", "M05"),
            ("y[d:Dst] =", "y[d:Dst] = 0; y[d:Dst] =", "M08"),
            ("return 1", "return 0", "M08"),
            ("255", "65535", "M07"),
            ("x[s] * w[s,d]", "(x[s] - 1) * 0", "M07"),
        ] {
            assert_eq!(
                specification(&TRANSFORM.replace(old, new))
                    .unwrap_err()
                    .code,
                code,
                "{new}"
            );
        }
    }
}
