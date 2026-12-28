//! Typecheck expressions once and keep the inferred widths for subsequent passes.
//! Slots use a per-path bit set. No source operation can turn one into a scalar.
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::lexer::Token;
use crate::{MAX_DEPTH, Result, Target};

#[derive(Clone, Copy)]
struct Range {
    domain: Option<usize>,
    w: u8,
    lo: u64,
    hi: u64,
}

impl Range {
    fn full(w: u8) -> Self {
        Self {
            domain: None,
            w,
            lo: 0,
            hi: mask(w),
        }
    }
}

#[derive(Clone, Default)]
struct State<'s> {
    rights: crate::ownership::Rights<'s>,
    mutable: BTreeSet<&'s str>,
    scalars: BTreeMap<&'s str, Range>,
    pending: BTreeMap<&'s str, u64>,
    observed: BTreeMap<&'s str, u64>,
}

impl<'s> State<'s> {
    fn join(&mut self, incoming: &[Self], at: Token<'s>, check: &Checker<'_, 's>) -> Result<()> {
        let first = &incoming[0];
        if incoming.iter().any(|s| !s.rights.compatible(&first.rights)) {
            return Err(at.error("E97", "ownership differs between continuing branches"));
        }
        self.rights = first.rights.clone();
        if let Some(other) = incoming.iter().find(|arm| arm.pending != first.pending) {
            let mut err = at.error("E37", "incompatible staged fields at join");
            for (&slot, &a) in &first.pending {
                let b = other.pending[slot];
                if a != b {
                    err = err.note(
                        check.parameter(slot),
                        format!(
                            "{slot} only in true branch [{}], only in false branch [{}]",
                            check.fields(slot, a & !b),
                            check.fields(slot, b & !a)
                        ),
                    );
                }
            }
            return Err(err);
        }
        self.pending.clone_from(&first.pending);
        for (name, bits) in &mut self.observed {
            *bits = incoming.iter().fold(u64::MAX, |a, b| a & b.observed[name]);
        }
        // Only names already visible before the branch survive the join.
        for (name, range) in &mut self.scalars {
            let original = *range;
            *range = first.scalars[name];
            for arm in &incoming[1..] {
                let other = arm.scalars[name];
                if range.domain != other.domain {
                    *range = original;
                    break;
                }
                range.lo = range.lo.min(other.lo);
                range.hi = range.hi.max(other.hi);
            }
        }
        Ok(())
    }
}

struct Checker<'a, 's> {
    proc: &'a Procedure<'s>,
    functions: &'a BTreeMap<&'s str, &'a Procedure<'s>>,
    obligations: bool,
    budgets: &'a BTreeMap<&'s str, (usize, usize)>,
    depth: usize,
    work: usize,
    params: &'a [(Token<'s>, Type)],
    nodes: &'a [Expression<'s>],
    widths: &'a mut [u8],
    resources: BTreeMap<&'s str, Type>,
    effects: BTreeSet<(&'s str, &'s str)>,
    linear: Vec<&'s str>,
    success: BTreeMap<&'s str, u64>,
    result: u8,
    returns: Option<usize>,
    records: &'a [Record<'s>],
    domains: &'a [Domain<'s>],
}

pub struct Verified<'s> {
    pub widths: Vec<u8>,
    pub proofs: Vec<crate::post::Snapshot<'s>>,
}

pub fn verify<'s>(
    program: &Program<'s>,
    target: Target,
    keep_going: bool,
) -> std::result::Result<Verified<'s>, Vec<crate::Diagnostic>> {
    let mut names = BTreeMap::new();
    let mut errors = Vec::new();
    let mut widths = vec![0; program.exprs.len()];
    let mut proofs = Vec::new();
    let mut functions = BTreeMap::new();
    let mut budgets = BTreeMap::new();
    for proc in &program.procs {
        if let Some(first) = names.get(proc.name.text) {
            errors.push(
                *proc
                    .name
                    .error("E11", "duplicate procedure")
                    .note(*first, "first declaration"),
            );
            if !keep_going {
                break;
            }
            continue;
        }
        names.insert(proc.name.text, proc.name);
        let mut checker = Checker {
            proc,
            functions: &functions,
            budgets: &budgets,
            depth: 0,
            work: 0,
            obligations: !proc.ensures.is_empty() || !proc.requires.is_empty(),
            params: &proc.params,
            nodes: &program.exprs,
            widths: &mut widths,
            resources: BTreeMap::new(),
            effects: BTreeSet::new(),
            linear: Vec::new(),
            success: BTreeMap::new(),
            result: proc.result,
            returns: proc.returns,
            domains: &program.domains,
            records: &program.records,
        };
        let typed = checker.procedure(proc, target);
        let obligations = checker.obligations;
        let budget = (checker.depth, checker.work);
        let checked = typed.and_then(|_| {
            if obligations {
                proofs.push(crate::post::verify(program, proc, &widths)?);
            }
            Ok(())
        });
        if let Err(error) = checked {
            errors.push(*error);
            if !keep_going {
                break;
            }
        } else if proc.internal {
            functions.insert(proc.name.text, proc);
            budgets.insert(proc.name.text, budget);
        }
    }
    if errors.is_empty() {
        Ok(Verified { widths, proofs })
    } else {
        Err(errors)
    }
}

fn comparison(op: &str) -> bool {
    matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=")
}

fn refine(nodes: &[Expression<'_>], state: &mut State<'_>, cond: Id, truth: bool) {
    let expr = &nodes[cond];
    if let Expr::Is(inner, domain, negative) = expr.kind {
        let subject = &nodes[inner];
        if truth != negative
            && matches!(subject.kind, Expr::Name)
            && !state.mutable.contains(subject.at.text)
            && let Some(scalar) = state.scalars.get_mut(subject.at.text)
            && scalar.domain.is_none()
        {
            scalar.domain = Some(domain);
        }
        return;
    }
    let Expr::Binary(a, b) = expr.kind else {
        return;
    };
    let mut op = expr.at.text;
    if !comparison(op) {
        return;
    }
    let (name, value) = match (&nodes[a].kind, &nodes[b].kind) {
        (Expr::Name, Expr::Literal(k) | Expr::Constant(k, _)) => (nodes[a].at.text, *k),
        (Expr::Literal(k) | Expr::Constant(k, _), Expr::Name) => {
            op = match op {
                "<" => ">",
                ">" => "<",
                "<=" => ">=",
                ">=" => "<=",
                v => v,
            };
            (nodes[b].at.text, *k)
        }
        _ => return,
    };
    if !truth {
        op = match op {
            "<" => ">=",
            "<=" => ">",
            "==" => "!=",
            "!=" => "==",
            ">" => "<=",
            _ => "<",
        };
    }
    let range = state.scalars.get_mut(name).expect("checked scalar");
    // Intersect in i128 to handle an empty edge at 0 or u64::MAX without wrapping.
    let mut lo = i128::from(range.lo);
    let mut hi = i128::from(range.hi);
    let k = i128::from(value);
    match op {
        "==" => {
            lo = lo.max(k);
            hi = hi.min(k);
        }
        "!=" => {
            lo += i128::from(lo == k);
            hi -= i128::from(hi == k);
        }
        ">" => lo = lo.max(k + 1),
        ">=" => lo = lo.max(k),
        "<" => hi = hi.min(k - 1),
        "<=" => hi = hi.min(k),
        _ => unreachable!(),
    }
    if lo <= hi {
        range.lo = lo as u64;
        range.hi = hi as u64;
    }
}

fn binary(at: Token<'_>, a: Range, b: Range) -> Result<Range> {
    if a.w == 1 {
        return Err(at.error("E12", "integer operand required"));
    }
    let w = a.w;
    let overflow = || at.error("E16", format!("possible overflow in {} for u{w}", at.text));
    let (lo, hi) = match at.text {
        "+" => (
            a.lo.checked_add(b.lo).ok_or_else(overflow)?,
            a.hi.checked_add(b.hi).ok_or_else(overflow)?,
        ),
        "-" => (
            a.lo.checked_sub(b.hi).ok_or_else(overflow)?,
            a.hi.checked_sub(b.lo).ok_or_else(overflow)?,
        ),
        "*" => (
            a.lo.checked_mul(b.lo).ok_or_else(overflow)?,
            a.hi.checked_mul(b.hi).ok_or_else(overflow)?,
        ),
        "<<" | ">>" if b.hi >= u64::from(w) => {
            return Err(at.error("E15", format!("shift count must be below {w}")));
        }
        ">>" => (a.lo >> b.hi, a.hi >> b.lo),
        "&" => (0, a.hi.min(b.hi)),
        "<<" | "|" | "^" | "+%" | "-%" | "*%" => return Ok(Range::full(w)),
        op if comparison(op) => return Ok(Range::full(1)),
        _ => unreachable!(),
    };
    if hi > mask(w) {
        return Err(overflow());
    }
    Ok(Range {
        w,
        lo,
        hi,
        domain: None,
    })
}

impl<'s> Checker<'_, 's> {
    fn parameter(&self, name: &str) -> Token<'s> {
        self.params
            .iter()
            .find(|(t, _)| t.text == name)
            .expect("checked parameter")
            .0
    }

    fn fields(&self, name: &str, bits: u64) -> String {
        let ty = self.resources[name];
        (0..ty.count)
            .filter(|i| bits & (1u64 << i) != 0)
            .map(|i| {
                ty.record
                    .map(|r| self.records[r].fields[usize::from(i)].name.to_string())
                    .unwrap_or_else(|| i.to_string())
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn status(&self, code: u64) -> String {
        if let Some(id) = self.returns {
            let domain = &self.domains[id];
            if let Some((name, _)) = domain.variants.iter().find(|(_, v)| **v == code) {
                return format!("{}.{name}", domain.name);
            }
        }
        code.to_string()
    }
    fn fresh(&self, state: &State<'s>, name: Token<'s>) -> Result<()> {
        if state.scalars.contains_key(name.text)
            || self.resources.contains_key(name.text)
            || self.proc.aliases.contains_key(name.text)
        {
            return Err(name.error("E11", "duplicate name or shadowing"));
        }
        Ok(())
    }

    fn resource(&self, name: Token<'s>, kind: Kind, access: bool) -> Result<Type> {
        let ty = self
            .resources
            .get(name.text)
            .filter(|ty| ty.kind == kind || (kind == Kind::View && ty.kind == Kind::Receipt))
            .ok_or_else(|| name.error("E20", format!("expected {kind:?} resource")))?;
        let required = match kind {
            Kind::View => "read",
            Kind::Signal => "acquire",
            Kind::Slot => "publish",
            Kind::Receipt => "consume",
            Kind::Int => unreachable!(),
        };
        if access && !self.effects.contains(&(required, name.text)) {
            return Err(name.error("E21", format!("missing effect for {}", name.text)));
        }
        Ok(*ty)
    }

    fn procedure(&mut self, proc: &Procedure<'s>, target: Target) -> Result<()> {
        let mut state = State::default();
        if proc.name.text.starts_with("__")
            || matches!(
                proc.name.text,
                "memset" | "memcpy" | "memmove" | "memcmp" | "bzero" | "bcopy" | "bcmp"
            )
        {
            return Err(proc.name.error("E06", "reserved runtime symbol"));
        }
        for &(name, ty) in &proc.params {
            self.fresh(&state, name)?;
            if proc.internal && ty.kind != Kind::Int && ty.mode != Mode::Loan {
                return Err(name.error("E77", "internal functions accept words and shared loans"));
            }
            if target == Target::Wasm32
                && matches!(ty.kind, Kind::Signal | Kind::Slot | Kind::Receipt)
            {
                return Err(name.error("E07", "atomic resources unavailable on wasm32"));
            }
            if ty.kind == Kind::Int {
                state.scalars.insert(
                    name.text,
                    Range {
                        domain: ty.domain,
                        ..Range::full(ty.width)
                    },
                );
            } else {
                if matches!(ty.kind, Kind::Slot | Kind::Receipt) {
                    if !self.linear.is_empty() && proc.order.is_none() {
                        return Err(name
                            .error("E22", "multiple endpoints require ordered [...] after uses")
                            .note(self.parameter(self.linear[0]), "first linear endpoint"));
                    }
                    self.linear.push(name.text);
                    if ty.kind == Kind::Slot {
                        state.pending.insert(name.text, 0);
                    } else {
                        state.observed.insert(name.text, 0);
                    }
                }
                self.resources.insert(name.text, ty);
            }
        }
        if let Some(order) = &proc.order {
            let ordered: Vec<_> = order.iter().map(|t| t.text).collect();
            let set: BTreeSet<_> = ordered.iter().copied().collect();
            if set.is_empty()
                || set.len() != ordered.len()
                || set != self.linear.iter().copied().collect()
            {
                let mut err = proc
                    .name
                    .error("E60", "ordered must list all linear resources exactly once");
                for &name in &self.linear {
                    err = err.note(self.parameter(name), format!("expected {name}"));
                }
                return Err(err);
            }
            self.linear = ordered;
        }
        for effect in &proc.effects {
            let kind = match effect.at.text {
                "read" | "write" => Kind::View,
                "acquire" => Kind::Signal,
                "publish" => Kind::Slot,
                "consume" => Kind::Receipt,
                _ => unreachable!(),
            };
            let ty = self.resource(effect.name, kind, false)?;
            if effect.at.text == "write" && !ty.writable() {
                return Err(effect
                    .name
                    .error("E98", "write requires own or edit memory"));
            }
            if !self.effects.insert((effect.at.text, effect.name.text)) {
                return Err(effect.at.error("E23", "duplicate effect"));
            }
            if let Some(code) = effect.success {
                if code > mask(self.result) {
                    return Err(effect.at.error("E10", "success code exceeds result type"));
                }
                self.success.insert(effect.name.text, code);
            }
        }
        if self
            .linear
            .iter()
            .any(|name| !self.success.contains_key(name))
        {
            return Err(proc
                .name
                .error("E21", "linear resource requires a terminal contract"));
        }
        let mut pending = proc.requires.clone();
        pending.reverse();
        while let Some(id) = pending.pop() {
            let node = &self.nodes[id];
            if matches!(node.kind, Expr::Is(..)) {
                refine(self.nodes, &mut state, id, true);
            } else if let Expr::Binary(a, b) = node.kind {
                if node.at.text == "&&" {
                    pending.extend([b, a]);
                } else if [a, b].iter().any(|&i| {
                    matches!(self.nodes[i].kind, Expr::Name)
                        && state.scalars.contains_key(self.nodes[i].at.text)
                }) {
                    refine(self.nodes, &mut state, id, true);
                }
            }
        }
        self.block(state, &proc.body, proc.name, false)?;
        Ok(())
    }

    fn function_range(&self, proc: &Procedure<'s>) -> Range {
        let mut state = State::default();
        state.scalars.insert(
            "result",
            Range {
                domain: proc.returns,
                ..Range::full(proc.result)
            },
        );
        let mut pending = proc.ensures.clone();
        pending.reverse();
        while let Some(id) = pending.pop() {
            let node = &self.nodes[id];
            if let Expr::Binary(a, b) = node.kind {
                if node.at.text == "&&" {
                    pending.extend([b, a]);
                } else if [a, b].iter().any(|&i| {
                    matches!(self.nodes[i].kind, Expr::Name) && self.nodes[i].at.text == "result"
                }) {
                    refine(self.nodes, &mut state, id, true);
                }
            }
        }
        state.scalars["result"]
    }

    fn pair(
        &mut self,
        state: &mut State<'s>,
        left: Id,
        right: Id,
        expected: Option<u8>,
        depth: usize,
    ) -> Result<(Range, Range)> {
        if expected.is_none() && matches!(self.nodes[left].kind, Expr::Literal(_)) {
            let b = self.value(state, right, None, depth)?;
            Ok((self.typed(state, left, Some(b.w), b.domain, depth)?, b))
        } else {
            let a = self.value(state, left, expected, depth)?;
            Ok((a, self.typed(state, right, Some(a.w), a.domain, depth)?))
        }
    }

    fn value(
        &mut self,
        state: &mut State<'s>,
        id: Id,
        expected: Option<u8>,
        depth: usize,
    ) -> Result<Range> {
        self.typed(state, id, expected, None, depth)
    }
    fn typed(
        &mut self,
        state: &mut State<'s>,
        id: Id,
        expected: Option<u8>,
        domain: Option<usize>,
        depth: usize,
    ) -> Result<Range> {
        let expr = &self.nodes[id];
        let at = expr.at;
        if depth >= MAX_DEPTH {
            return Err(at.error("E90", "expression nesting limit exceeded"));
        }
        let range = match &expr.kind {
            Expr::Choice(binding, tree) => {
                if let Some(b) = binding {
                    self.fresh(state, b.name)?;
                    let value = self.typed(
                        state,
                        b.subject,
                        b.hint.map(|t| t.width),
                        b.hint.and_then(|t| t.domain),
                        depth + 1,
                    )?;
                    state.scalars.insert(b.name.text, value);
                }
                let result = self.typed(state, *tree, expected, domain, depth + 1)?;
                if let Some(b) = binding {
                    state.scalars.remove(b.name.text);
                }
                result
            }
            Expr::Select(condition, left, right) => {
                self.value(state, *condition, Some(1), depth + 1)?;
                let (mut yes, mut no) = (state.clone(), state.clone());
                refine(self.nodes, &mut yes, *condition, true);
                refine(self.nodes, &mut no, *condition, false);
                let a = self.typed(&mut yes, *left, expected, domain, depth + 1)?;
                if a.w == 1 {
                    return Err(at.error("E92", "when expression requires scalar word results"));
                }
                let b = self.typed(&mut no, *right, Some(a.w), a.domain, depth + 1)?;
                for (key, value) in &mut state.observed {
                    *value = yes.observed[key] & no.observed[key];
                }
                Range {
                    lo: a.lo.min(b.lo),
                    hi: a.hi.max(b.hi),
                    ..a
                }
            }
            Expr::Join(_, left, right) => {
                self.value(state, *left, Some(1), depth + 1)?;
                self.value(state, *right, Some(1), depth + 1)?;
                Range::full(1)
            }
            Expr::Is(inner, domain, _) => {
                self.value(state, *inner, Some(self.domains[*domain].width), depth + 1)?;
                Range::full(1)
            }
            Expr::Wrap(inner, domain) => {
                let d = &self.domains[*domain];
                let spec = d.value.expect("value class");
                let x = self.value(state, *inner, Some(d.width), depth + 1)?;
                if x.lo < spec.low || x.hi > spec.high {
                    return Err(at.error(
                        "E91",
                        format!(
                            "{} requires {}..{}, got {}..{}",
                            d.name, spec.low, spec.high, x.lo, x.hi
                        ),
                    ));
                }
                Range {
                    domain: Some(*domain),
                    ..x
                }
            }
            Expr::Unbox(inner) => {
                let x = self.value(state, *inner, None, depth + 1)?;
                let d = x
                    .domain
                    .and_then(|id| self.domains[id].value)
                    .filter(|d| d.member == at.text)
                    .ok_or_else(|| at.error("E91", "unknown value class member on this path"))?;
                Range {
                    w: x.w,
                    domain: None,
                    lo: d.low,
                    hi: d.high,
                }
            }
            Expr::Reference(_) => {
                return Err(at.error("E77", "&object is only valid for a loan parameter"));
            }
            Expr::Call(args) => {
                let f = *self.functions.get(at.text).ok_or_else(|| {
                    at.error(
                        "E78",
                        format!("unknown or unavailable function {}", at.text),
                    )
                })?;
                if f.params.len() != args.len() {
                    return Err(at
                        .error(
                            "E77",
                            format!("expected {} arguments, got {}", f.params.len(), args.len()),
                        )
                        .note(f.name, "declared here"));
                }
                for (id, (_, ty)) in args.iter().zip(&f.params) {
                    if ty.mode == Mode::Loan {
                        let arg = &self.nodes[*id];
                        let Expr::Reference(name) = arg.kind else {
                            return Err(arg.at.error("E77", "pass &object for a loan parameter"));
                        };
                        let key = state.rights.access(self.proc, name, "loan")?;
                        if !self.resources.get(key.text).is_some_and(|s| {
                            s.kind == Kind::View
                                && (s.record, s.width, s.count) == (ty.record, ty.width, ty.count)
                        }) {
                            return Err(name.error("E77", "loan type or extent mismatch"));
                        }
                        if !self.effects.contains(&("read", key.text)) {
                            return Err(
                                name.error("E21", "passing a loan requires read permission")
                            );
                        }
                        continue;
                    }
                    self.typed(state, *id, Some(ty.width), ty.domain, depth + 1)?;
                }
                self.obligations |= !f.requires.is_empty();
                let (d, n) = self.budgets[at.text];
                self.depth = self.depth.max(d + 1);
                self.work += 1 + n;
                if self.depth > 32 || self.work > 65536 {
                    return Err(at.error("E79", "call tree exceeds depth 32 or 65536 calls"));
                }
                self.function_range(f)
            }
            Expr::Outcome(_) | Expr::Not(_) | Expr::Old(_) => {
                return Err(at.error("E70", "postcondition operator in executable code"));
            }
            Expr::Literal(k) => {
                let w = expected.unwrap_or(64);
                if w == 1 || *k > mask(w) {
                    return Err(at.error("E10", "literal requires a fitting unsigned type"));
                }
                Range {
                    w,
                    lo: *k,
                    hi: *k,
                    domain: None,
                }
            }
            Expr::Constant(value, ty) => Range {
                w: ty.width,
                lo: *value,
                hi: *value,
                domain: ty.domain,
            },
            Expr::Code(inner) => {
                let x = self.value(state, *inner, None, depth + 1)?;
                if x.domain.is_some_and(|id| self.domains[id].value.is_some()) {
                    return Err(at.error("E91", "use the underlying value member"));
                }
                if x.domain.is_some_and(|id| self.domains[id].address) != (at.text == "raw") {
                    return Err(at.error(
                        "E58",
                        "raw() is for typed addresses, code() is for enums and errors",
                    ));
                }
                if x.domain.is_none() {
                    return Err(at.error("E55", "code expects a nominal value"));
                }
                Range { domain: None, ..x }
            }
            Expr::Member(index) => {
                let at = state.rights.access(self.proc, at, "read")?;
                let ty = self.resource(at, Kind::View, true)?;
                if ty.kind == Kind::Receipt {
                    *state.observed.get_mut(at.text).expect("receipt") |= 1u64 << index;
                }
                let field = ty.element(self.records, *index);
                Range {
                    domain: field.domain,
                    ..Range::full(field.width)
                }
            }
            Expr::Name => *state
                .scalars
                .get(at.text)
                .ok_or_else(|| at.error("E13", "unknown scalar or attempted resource copy"))?,
            Expr::Acquire(name) => Range::full(self.resource(*name, Kind::Signal, true)?.width),
            Expr::Index(index) => {
                let at = state.rights.access(self.proc, at, "read")?;
                let ty = self.resource(at, Kind::View, true)?;
                let i = self.value(state, *index, None, depth + 1)?;
                if i.domain.is_some() {
                    return Err(at.error("E55", "integer index required"));
                }
                if i.w == 1 || i.hi >= u64::from(ty.count) {
                    return Err(at.error("E24", format!("index not proven below {}", ty.count)));
                }
                if ty.kind == Kind::Receipt && i.lo == i.hi {
                    *state.observed.get_mut(at.text).expect("receipt") |= 1u64 << i.lo;
                }
                Range::full(ty.width)
            }
            Expr::Bits {
                base,
                offset,
                length,
                width,
            } => {
                let x = self.value(state, *base, width.or(expected), depth + 1)?;
                if x.domain.is_some() {
                    return Err(at.error("E55", "integer required"));
                }
                if x.w == 1
                    || *length == 0
                    || *offset >= u64::from(x.w)
                    || *length > u64::from(x.w) - offset
                {
                    return Err(at.error("E14", "field outside integer"));
                }
                Range {
                    domain: None,
                    w: x.w,
                    lo: 0,
                    hi: (x.hi >> offset).min(mask(*length as u8)),
                }
            }
            Expr::Pack { width, values } => {
                let (mut lo, mut hi) = (0, 0);
                for &(field, arg) in values {
                    let x = self.value(state, arg, Some(*width), depth + 1)?;
                    if x.hi > mask(field.length) {
                        return Err(self.nodes[arg]
                            .at
                            .error("E46", "value may not fit wire field"));
                    }
                    lo |= x.lo << field.offset;
                    hi |= x.hi << field.offset;
                }
                Range {
                    w: *width,
                    lo,
                    hi,
                    domain: None,
                }
            }
            Expr::Binary(left, right) => {
                let context = if comparison(at.text) { None } else { expected };
                let (a, b) = self.pair(state, *left, *right, context, depth + 1)?;
                if a.domain.is_some() && !matches!(at.text, "==" | "!=") {
                    return Err(at.error("E55", "only nominal equality is allowed"));
                }
                binary(at, a, b)?
            }
        };
        if expected.is_some() && domain != range.domain {
            let label = |d: Option<usize>, w: u8| {
                d.map(|i| self.domains[i].name.to_string())
                    .unwrap_or_else(|| format!("u{w}"))
            };
            let mut err = at.error(
                "E55",
                format!(
                    "expected {}, got {}",
                    label(domain, expected.unwrap_or(0)),
                    label(range.domain, range.w)
                ),
            );
            for id in [domain, range.domain].into_iter().flatten() {
                let def = &self.domains[id];
                err = err.note(def.at, format!("domain {} declared here", def.name));
            }
            return Err(err);
        }
        if let Some(w) = expected
            && range.w != w
        {
            return Err(at.error("E12", format!("expected {w} bits, got {}", range.w)));
        }
        self.widths[id] = range.w;
        Ok(range)
    }

    fn block(
        &mut self,
        mut state: State<'s>,
        body: &Block<'s>,
        origin: Token<'s>,
        fallthrough: bool,
    ) -> Result<Option<State<'s>>> {
        let mut done = false;
        for (position, stmt) in body.iter().enumerate() {
            let at = stmt.at;
            if done {
                return Err(at.error("E34", "statement after terminal operation"));
            }
            match &stmt.kind {
                Stmt::Move(source, dest) => {
                    state
                        .rights
                        .change(self.proc, &self.resources, *source, Some(*dest), "move")?
                }
                Stmt::Drop(name) => {
                    state
                        .rights
                        .change(self.proc, &self.resources, *name, None, "drop")?
                }
                Stmt::Store(name, index, value) => {
                    let name = state.rights.access(self.proc, *name, "write")?;
                    let ty = *self
                        .resources
                        .get(name.text)
                        .filter(|ty| ty.writable() && self.effects.contains(&("write", name.text)))
                        .ok_or_else(|| {
                            name.error(
                                "E98",
                                "store requires exclusive memory and write permission",
                            )
                        })?;
                    if *index >= u64::from(ty.count) {
                        return Err(at.error("E24", "store outside object"));
                    }
                    let field = ty.element(self.records, *index);
                    self.typed(&mut state, *value, Some(field.width), field.domain, 0)?;
                }
                Stmt::Scope {
                    borrow,
                    index,
                    body,
                    discard,
                } => {
                    if let Some(key) = index {
                        self.fresh(&state, *key)?;
                    }
                    let old = (self.obligations, self.depth, self.work);
                    let mut child = state.clone();
                    if let Some(binding) = borrow {
                        child.rights.change(
                            self.proc,
                            &self.resources,
                            binding.0,
                            Some(binding.1),
                            at.text,
                        )?;
                    }
                    let end = self.block(child, body, at, true)?;
                    if *discard {
                        (self.obligations, self.depth, self.work) = old;
                    } else if let Some(mut live) = end {
                        if borrow.is_some() {
                            live.rights.end();
                        }
                        state.join(&[live], at, self)?;
                    } else {
                        done = true;
                    }
                }
                Stmt::Limit(name, limit) => {
                    let r = state.scalars[name.text];
                    if r.w == 1 || r.domain.is_some() || r.hi > *limit {
                        return Err(
                            at.error("E83", format!("loop requires an integer bound <= {limit}"))
                        );
                    }
                }
                Stmt::Assign(name, id) => {
                    if !state.mutable.contains(name.text) {
                        return Err(at.error("E82", format!("{} is not mutable", name.text)));
                    }
                    let old = state.scalars[name.text];
                    let r = self.typed(&mut state, *id, Some(old.w), old.domain, 0)?;
                    state.scalars.insert(name.text, r);
                }
                Stmt::Let {
                    mutable,
                    name,
                    annotation,
                    value,
                } => {
                    self.fresh(&state, *name)?;
                    let range = self.typed(
                        &mut state,
                        *value,
                        annotation.map(|ty| ty.width),
                        annotation.and_then(|ty| ty.domain),
                        0,
                    )?;
                    if *mutable {
                        if range.w == 1 {
                            return Err(name.error("E82", "mutable bindings need a word type"));
                        }
                        state.mutable.insert(name.text);
                    }
                    state.scalars.insert(name.text, range);
                }
                Stmt::Checked {
                    name,
                    annotation,
                    left,
                    right,
                    failure,
                } => {
                    self.fresh(&state, *name)?;
                    if matches!(at.text, "offset_checked" | "distance_checked") {
                        let a = self.value(&mut state, *left, None, 0)?;
                        if !a.domain.is_some_and(|id| self.domains[id].address) {
                            return Err(self.nodes[*left]
                                .at
                                .error("E58", "expected a typed address"));
                        }
                        let offset = at.text == "offset_checked";
                        let domain = if offset { a.domain } else { None };
                        self.typed(
                            &mut state,
                            *right,
                            Some(a.w),
                            if offset { None } else { a.domain },
                            0,
                        )?;
                        if annotation.is_some_and(|ty| ty.width != a.w || ty.domain != domain) {
                            return Err(
                                name.error("E58", "incorrect address operation result type")
                            );
                        }
                        self.block(state.clone(), failure, at, false)?;
                        state.scalars.insert(
                            name.text,
                            Range {
                                domain,
                                ..Range::full(a.w)
                            },
                        );
                        continue;
                    }
                    if annotation.and_then(|ty| ty.domain).is_some() {
                        return Err(at.error("E55", "integer required"));
                    }
                    let (a, _) =
                        self.pair(&mut state, *left, *right, annotation.map(|ty| ty.width), 0)?;
                    if a.domain.is_some() {
                        return Err(at.error("E55", "integer required"));
                    }
                    if a.w == 1 {
                        return Err(at.error("E12", "integer operand required"));
                    }
                    self.block(state.clone(), failure, at, false)?;
                    state.scalars.insert(name.text, Range::full(a.w));
                }
                Stmt::Guard(cond, failure) => {
                    self.value(&mut state, *cond, Some(1), 0)?;
                    let mut other = state.clone();
                    refine(self.nodes, &mut other, *cond, false);
                    self.block(other, failure, at, false)?;
                    refine(self.nodes, &mut state, *cond, true);
                }
                Stmt::If(cond, yes, no) => {
                    self.value(&mut state, *cond, Some(1), 0)?;
                    let mut live = Vec::new();
                    let can_continue = fallthrough || position + 1 < body.len();
                    for (truth, branch) in [(true, yes), (false, no)] {
                        let mut path = state.clone();
                        refine(self.nodes, &mut path, *cond, truth);
                        if let Some(output) = self.block(path, branch, at, can_continue)? {
                            live.push(output);
                        }
                    }
                    if live.is_empty() {
                        done = true;
                    } else {
                        state.join(&live, at, self)?;
                    }
                }
                Stmt::Stage { slot, index, value } => {
                    let slot = state.rights.access(self.proc, *slot, "stage")?;
                    let ty = self.resource(slot, Kind::Slot, false)?;
                    if *index >= u64::from(ty.count) {
                        return Err(at.error("E24", "field outside slot"));
                    }
                    let bit = 1u64 << index;
                    if state.pending[slot.text] & bit != 0 {
                        return Err(at.error(
                            "E35",
                            format!("field {} already staged", self.fields(slot.text, bit)),
                        ));
                    }
                    let field = ty.element(self.records, *index);
                    self.typed(&mut state, *value, Some(field.width), field.domain, 0)?;
                    *state.pending.get_mut(slot.text).expect("slot") |= bit;
                }
                Stmt::Return(id) => {
                    state.rights.complete(self.proc, at)?;
                    if !self.linear.is_empty() {
                        let mut err = at.error("E30", "live linear resource on return");
                        for &name in &self.linear {
                            err = err
                                .note(self.parameter(name), format!("{name} has no disposition"));
                        }
                        return Err(err);
                    }
                    self.typed(&mut state, *id, Some(self.result), self.returns, 0)?;
                    done = true;
                }
                Stmt::Finish { actions, result } => {
                    state.rights.complete(self.proc, at)?;
                    if at.text == "finish" {
                        if self.linear.is_empty()
                            || actions
                                .iter()
                                .map(|(_, n)| self.proc.root(n.text))
                                .ne(self.linear.iter().copied())
                        {
                            let mut err =
                                at.error("E61", format!("expected finish order {:?}", self.linear));
                            for (i, &name) in self.linear.iter().enumerate() {
                                err = err.note(
                                    self.parameter(name),
                                    format!("position {}: {name}", i + 1),
                                );
                            }
                            return Err(err);
                        }
                    } else if self.linear.len() > 1 {
                        return Err(at.error("E61", "finish [...] must resolve every resource"));
                    }
                    for &(op, slot) in actions {
                        let slot = state.rights.access(self.proc, slot, "finish")?;
                        let kind = if matches!(op.text, "consume" | "retain") {
                            Kind::Receipt
                        } else {
                            Kind::Slot
                        };
                        self.resource(slot, kind, true)?;
                    }
                    let r = self.typed(&mut state, *result, Some(self.result), self.returns, 0)?;
                    for &(op, slot) in actions {
                        let slot = Token {
                            text: self.proc.root(slot.text),
                            ..slot
                        };
                        let ty = self.resources[slot.text];
                        let code = self.success[slot.text];
                        if matches!(op.text, "publish" | "consume") {
                            if r.lo != code || r.hi != code {
                                return Err(op
                                    .error(
                                        "E31",
                                        format!(
                                            "{} requires success code {}",
                                            slot.text,
                                            self.status(code)
                                        ),
                                    )
                                    .note(self.parameter(slot.text), "resource declared here"));
                            }
                            if ty.kind == Kind::Receipt
                                && state.observed[slot.text] != mask(ty.count)
                            {
                                let missing = self.fields(slot.text, !state.observed[slot.text]);
                                return Err(op.error("E38", format!("receipt fields not read on every live path [{missing}] in {}",slot.text))
                                    .note(self.parameter(slot.text),"receipt declared here"));
                            }
                            if ty.kind == Kind::Slot && state.pending[slot.text] != mask(ty.count) {
                                let missing = self.fields(slot.text, !state.pending[slot.text]);
                                return Err(op
                                    .error(
                                        "E32",
                                        format!(
                                            "uninitialized fields [{missing}] in {}",
                                            slot.text
                                        ),
                                    )
                                    .note(self.parameter(slot.text), "slot declared here"));
                            }
                        } else if (r.lo..=r.hi).contains(&code) {
                            return Err(op
                                .error(
                                    "E33",
                                    format!("refusal may report success {}", self.status(code)),
                                )
                                .note(self.parameter(slot.text), "resource declared here"));
                        }
                    }
                    done = true;
                }
            }
        }
        if done {
            Ok(None)
        } else if fallthrough {
            Ok(Some(state))
        } else {
            Err(origin.error(
                "E36",
                "all paths must return or resolve their linear resource",
            ))
        }
    }
}
