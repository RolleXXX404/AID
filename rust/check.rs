//! Typecheck expressions once and keep the inferred widths for subsequent passes.
//! Slots use a per-path bit set. No source operation can turn one into a scalar.
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::ast::*;
use crate::lexer::Token;
use crate::numeric::{self, Widths, floating, signed};
use crate::{MAX_DEPTH, Result, Target, cost};
mod flags;
mod integers;
mod patterns;

struct CallBorrow<'s> {
    name: Token<'s>,
    exclusive: bool,
    span: Option<(u64, u64)>,
}

#[derive(Clone, Copy)]
struct Range {
    domain: Option<usize>,
    cast: Option<usize>,
    zeros: u64,
    ones: u64,
    excluded: u8,
    w: u8,
    lo: u64,
    hi: u64,
}

impl Range {
    // Called on the success edge of checked division or after proving nonzero.
    fn quotient(self, divisor: Self, remainder: bool) -> Self {
        let min = divisor.lo.max(1);
        let max = divisor.hi;
        if max == 0 {
            return Self::full(self.w);
        }
        let (lo, hi) = if !remainder {
            (self.lo / max, self.hi / min)
        } else if self.hi < min {
            (self.lo, self.hi)
        } else if min == max && self.lo / min == self.hi / min {
            (self.lo % min, self.hi % min)
        } else {
            (0, self.hi.min(max - 1))
        };
        Self {
            lo,
            hi,
            ..Self::full(self.w)
        }
    }

    fn division_exclusions(self) -> u8 {
        let mut holes = self.excluded;
        if signed(self.domain) {
            let zero = numeric::sign(self.w);
            let span = self.lo..=self.hi;
            if !span.contains(&zero) {
                holes |= integers::ZERO;
            }
            if !span.contains(&(zero - 1)) {
                holes |= integers::MINUS_ONE;
            }
        }
        holes
    }

    fn union(mut self, other: Self) -> Self {
        if self.cast != other.cast {
            self.cast = None;
        }
        self.zeros &= other.zeros;
        self.ones &= other.ones;
        self.excluded = self.division_exclusions() & other.division_exclusions();
        self.lo = self.lo.min(other.lo);
        self.hi = self.hi.max(other.hi);
        self
    }

    fn view(self) -> Self {
        Self {
            domain: self.cast.or(self.domain),
            cast: None,
            ..self
        }
    }

    fn full(w: u8) -> Self {
        Self {
            domain: None,
            cast: None,
            zeros: 0,
            ones: 0,
            excluded: 0,
            w,
            lo: 0,
            hi: mask(w),
        }
    }

    // Called after the independent check that every shift count is legal.
    // At most 64 choices. Within one band of equal discarded bits, projection
    // of the surviving low bits is monotone. Crossing a band includes both
    // zero and the largest multiple representable at that shift.
    fn shifted(self, count: Self) -> Self {
        let all = mask(self.w);
        let mut out = Self::full(self.w);
        out.zeros = (1u64 << count.lo) - 1;
        if count.lo == count.hi {
            out.zeros |= (self.zeros << count.lo) & all;
            out.ones = (self.ones << count.lo) & all;
        }
        if self.hi <= all >> count.hi {
            out.lo = self.lo << count.lo;
            out.hi = self.hi << count.hi;
            return out;
        }
        out.lo = all;
        out.hi = 0;
        for n in count.lo..=count.hi {
            let kept = all >> n;
            let (lo, hi) = if (self.lo ^ self.hi) & !kept == 0 {
                (self.lo & kept, self.hi & kept)
            } else {
                (0, kept)
            };
            out.lo = out.lo.min(lo << n);
            out.hi = out.hi.max(hi << n);
        }
        out
    }
}

#[derive(Clone, Copy)]
struct Compared {
    id: Id,
    bounds: [(u64, u64); 2],
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Relation {
    Division,
    AtLeast,
    Greater,
}

#[derive(Clone, Default)]
struct State<'s> {
    // At key x, row[y] is an upper bound on the unsigned sum x+y.
    // Rows of immutable copies are shared until new evidence is added.
    sums: BTreeMap<&'s str, Rc<BTreeMap<&'s str, u64>>>,
    pairs: BTreeSet<(&'s str, &'s str, Relation)>,
    compared: Option<Compared>,
    dead: bool,
    rights: crate::ownership::Rights<'s>,
    // Branches share the identity of each mutable scalar until a write.
    // This is checker state only. It also distinguishes a self-assignment.
    mutable: BTreeMap<&'s str, Rc<()>>,
    scalars: BTreeMap<&'s str, Range>,
    saved: BTreeMap<&'s str, flags::Test<'s>>,
    // Only immutable bindings in this scope can provide an annotation hint.
    decimal_choices: BTreeMap<&'s str, Token<'s>>,
    cells: BTreeMap<(&'s str, u64), Range>,
    pending: BTreeMap<&'s str, u64>,
    observed: BTreeMap<&'s str, u64>,
}

impl<'s> State<'s> {
    fn extent(&mut self, nodes: &[Expression<'s>], a: Id, b: Id, op: &str, truth: bool) {
        let (size, diff, strict) = match (op, truth) {
            ("<", true) | (">=", false) => (a, b, true),
            ("<=", true) | (">", false) => (a, b, false),
            (">", true) | ("<=", false) => (b, a, true),
            (">=", true) | ("<", false) => (b, a, false),
            ("==", true) | ("!=", false) if matches!(nodes[a].kind, Expr::Name) => (a, b, false),
            ("==", true) | ("!=", false) => (b, a, false),
            _ => return,
        };
        let Expr::Binary(capacity, base) = nodes[diff].kind else {
            return;
        };
        if nodes[diff].at.text != "-"
            || !matches!(nodes[size].kind, Expr::Name)
            || !matches!(nodes[base].kind, Expr::Name)
        {
            return;
        }
        let (x, y) = (nodes[size].at.text, nodes[base].at.text);
        for key in [x, y] {
            if self.mutable.contains_key(key)
                || !self
                    .scalars
                    .get(key)
                    .is_some_and(|s| s.domain.is_none() && s.w != 1)
            {
                return;
            }
        }
        let Some(maximum) =
            literal(&nodes[capacity]).and_then(|n| n.checked_sub(u64::from(strict)))
        else {
            return;
        };
        for (lhs, rhs) in [(x, y), (y, x)] {
            let row = Rc::make_mut(self.sums.entry(lhs).or_default());
            row.entry(rhs)
                .and_modify(|old| *old = (*old).min(maximum))
                .or_insert(maximum);
        }
    }

    fn sum_bound(&self, x: &str, y: &str) -> Option<u64> {
        [(x, y), (y, x)]
            .into_iter()
            .filter_map(|(lhs, rhs)| self.sums.get(lhs)?.get(rhs).copied())
            .min()
    }

    fn order(&mut self, a: &Expression<'s>, b: &Expression<'s>, operation: &str, truth: bool) {
        let x = a.at.text;
        let y = b.at.text;
        if !matches!(a.kind, Expr::Name)
            || !matches!(b.kind, Expr::Name)
            || x == y
            || self.mutable.contains_key(x)
            || self.mutable.contains_key(y)
        {
            return;
        }
        let (Some(lhs), Some(rhs)) = (self.scalars.get(x), self.scalars.get(y)) else {
            return;
        };
        if lhs.w != rhs.w
            || lhs.domain != rhs.domain
            || (lhs.domain.is_some() && !signed(lhs.domain))
        {
            return;
        }
        let (left, right, strict) = match (operation, truth) {
            (">=", true) | ("<", false) => (x, y, false),
            ("<=", true) | (">", false) => (y, x, false),
            (">", true) | ("<=", false) => (x, y, true),
            ("<", true) | (">=", false) => (y, x, true),
            ("==", true) | ("!=", false) => {
                self.pairs.insert((y, x, Relation::AtLeast));
                (x, y, false)
            }
            _ => return,
        };
        self.pairs.insert((left, right, Relation::AtLeast));
        if strict {
            self.pairs.insert((left, right, Relation::Greater));
        }
    }

    fn place(&mut self, nodes: &[Expression<'s>], id: Id) -> Option<&mut Range> {
        let expr = &nodes[id];
        let name = expr.at.text;
        match expr.kind {
            Expr::Name => self.scalars.get_mut(name),
            Expr::Member(index) => self.cells.get_mut(&(name, index)),
            Expr::RowField(i, field) => self.cells.get_mut(&(
                name,
                literal(&nodes[i])?.checked_mul(64)?.checked_add(field)?,
            )),
            Expr::Index(i) => self.cells.get_mut(&(name, literal(&nodes[i])?)),
            _ => None,
        }
    }

    fn invalidate(&mut self, proc: &Procedure<'s>, name: &'s str) {
        let root = proc.root(name);
        self.cells.retain(|(alias, _), _| proc.root(alias) != root);
    }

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
        self.join_flags(incoming);
        for (name, bits) in &mut self.observed {
            *bits = incoming.iter().fold(u64::MAX, |a, b| a & b.observed[name]);
        }
        // Type and resource obligations still apply to impossible branches.
        // Facts on a continuation depend only on possible predecessors.
        self.dead = incoming.iter().all(|s| s.dead);
        let active = incoming.iter().filter(|s| self.dead || !s.dead);
        // Only immutable bindings in the enclosing scope can carry a
        // two-operand witness across a join or the end of an iteration.
        if incoming.iter().any(|arm| !arm.pairs.is_empty()) {
            let mut first = active.clone().next().expect("nonempty join").pairs.clone();
            first.retain(|pair| {
                self.scalars.contains_key(pair.0)
                    && self.scalars.contains_key(pair.1)
                    && active.clone().all(|arm| arm.pairs.contains(pair))
            });
            self.pairs = first;
        } else {
            self.pairs.clear();
        }
        // A scope can recycle a local name after the join. Keep both
        // operands in the enclosing scope and take the weakest common cap.
        if incoming.iter().any(|arm| !arm.sums.is_empty()) {
            let mut limits = active.clone().next().expect("nonempty join").sums.clone();
            limits.retain(|name, row| {
                if !self.scalars.contains_key(name) {
                    return false;
                }
                Rc::make_mut(row).retain(|key, n| {
                    if !self.scalars.contains_key(key) {
                        return false;
                    }
                    for other in active.clone().skip(1) {
                        let Some(limit) = other.sums.get(name).and_then(|r| r.get(key)) else {
                            return false;
                        };
                        *n = (*n).max(*limit);
                    }
                    true
                });
                !row.is_empty()
            });
            self.sums = limits;
        } else {
            self.sums.clear();
        }
        let mut cells = active.clone().next().expect("nonempty join").cells.clone();
        for arm in active.clone().skip(1) {
            cells.retain(|key, range| {
                if let Some(value) = arm.cells.get(key) {
                    *range = range.union(*value);
                    true
                } else {
                    false
                }
            });
        }
        self.cells = cells;
        for (name, range) in &mut self.scalars {
            *range = active
                .clone()
                .map(|s| s.scalars[name])
                .reduce(Range::union)
                .expect("nonempty join");
        }
        Ok(())
    }
}

/// Installed only after checking the body and discharging all obligations.
/// A caller sees the contract and its static cost, never inferred body facts.
#[derive(Clone, Copy)]
struct Callee<'a, 's> {
    procedure: &'a Procedure<'s>,
    depth: usize,
    work: usize,
    steps: u64,
    result: Range,
}

struct Checker<'a, 's> {
    proc: &'a Procedure<'s>,
    statement_rhs: Option<Id>,
    functions: &'a BTreeMap<&'s str, Callee<'a, 's>>,
    earlier: &'a [cost::Report],
    ledger: cost::Ledger<'s>,
    obligations: bool,
    depth: usize,
    work: usize,
    steps: u64,
    params: &'a [(Token<'s>, Type)],
    nodes: &'a [Expression<'s>],
    widths: &'a mut Widths,
    resources: BTreeMap<&'s str, Type>,
    effects: BTreeSet<(&'s str, &'s str)>,
    linear: Vec<&'s str>,
    success: BTreeMap<&'s str, u64>,
    result: u8,
    returns: Option<usize>,
    records: &'a [Record<'s>],
    domains: &'a [Domain<'s>],
}

pub struct Verified {
    pub widths: Widths,
    pub proofs: Vec<crate::post::Snapshot>,
    pub costs: Vec<cost::Report>,
}

pub fn verify<'s>(
    program: &Program<'s>,
    target: Target,
    keep_going: bool,
    group_size: usize,
    mut cache: Option<&mut crate::revisions::Cache>,
) -> std::result::Result<Verified, Vec<crate::Diagnostic>> {
    let mut names = BTreeMap::new();
    let mut errors = Vec::new();
    let mut widths = Widths::new(program.exprs.len());
    let mut proofs = Vec::new();
    let mut costs = Vec::new();
    let mut functions = BTreeMap::new();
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
            statement_rhs: None,
            functions: &functions,
            earlier: &costs,
            ledger: cost::Ledger::default(),
            depth: 0,
            work: 0,
            steps: 0,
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
        let (depth, work) = (checker.depth, checker.work);
        let steps = checker.steps;
        if typed.is_ok() {
            let report = checker
                .ledger
                .report(proc.name.text, proc.compute, depth, work, steps);
            costs.push(report);
        }
        let checked = typed.and_then(|_| {
            if obligations {
                proofs.push(crate::post::verify(
                    program,
                    proc,
                    &widths,
                    group_size,
                    cache.as_deref_mut(),
                )?);
            }
            Ok(())
        });
        if let Err(error) = checked {
            errors.push(*error);
            if !keep_going {
                break;
            }
        } else if proc.internal {
            functions.insert(
                proc.name.text,
                Callee {
                    procedure: proc,
                    depth,
                    work,
                    steps,
                    result: function_range(&program.exprs, proc),
                },
            );
        }
    }
    if errors.is_empty() {
        Ok(Verified {
            widths,
            proofs,
            costs,
        })
    } else {
        Err(errors)
    }
}

fn comparison(op: &str) -> bool {
    matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=")
}

fn literal(node: &Expression<'_>) -> Option<u64> {
    match node.kind {
        Expr::Literal(v) | Expr::Constant(v, _) => Some(v),
        _ => None,
    }
}

fn refine_mask<'s>(
    nodes: &[Expression<'s>],
    state: &mut State<'s>,
    subject: Id,
    mut op: &str,
    mut k: u64,
) {
    let node = &nodes[subject];
    let (word, bits) = match node.kind {
        Expr::Binary(x, y) if node.at.text == "&" => {
            match (literal(&nodes[x]), literal(&nodes[y])) {
                (Some(m), _) => (y, m),
                (_, Some(m)) => (x, m),
                _ => return,
            }
        }
        Expr::Bits {
            base,
            offset,
            length,
            ..
        } if offset < 64 && length > 0 && length <= 64 - offset => {
            if k > mask(length as u8) {
                if op == "==" && state.place(nodes, base).is_some() {
                    state.dead = true;
                }
                return;
            }
            k <<= offset;
            (base, mask(length as u8) << offset)
        }
        _ => return,
    };
    let Some(value) = state.place(nodes, word) else {
        return;
    };
    if value.domain.is_some() {
        return;
    }
    if k == 0 {
        op = match op {
            "<=" => "==",
            ">" => "!=",
            _ => op,
        };
    }
    if op == "!=" && bits.is_power_of_two() && (k == 0 || k == bits) {
        k ^= bits;
    } else if op != "==" {
        return;
    }
    let zeros = value.zeros | (bits & !k);
    let ones = value.ones | k;
    let lo = value.lo.max(ones);
    let hi = value.hi.min(mask(value.w) & !zeros);
    if k & !bits != 0 || zeros & ones != 0 || lo > hi {
        state.dead = true;
        return;
    }
    *value = Range {
        zeros,
        ones,
        lo,
        hi,
        ..*value
    };
}

fn refine_pair(
    nodes: &[Expression<'_>],
    state: &mut State<'_>,
    ids: [Id; 2],
    op: &str,
    truth: bool,
    facts: Compared,
) {
    // Both names refer to the current binding. Never use textual equality
    // of two computations, which could be independent observations.
    let [a, b] = ids;
    if matches!(nodes[a].kind, Expr::Name)
        && matches!(nodes[b].kind, Expr::Name)
        && nodes[a].at.text == nodes[b].at.text
    {
        state.dead |= matches!(op, "!=" | "<" | ">") == truth;
        return;
    }
    for (i, id) in ids.into_iter().enumerate() {
        if !matches!(nodes[id].kind, Expr::Name) {
            continue;
        }
        let Some(range) = state.scalars.get_mut(nodes[id].at.text) else {
            continue;
        };
        let (low, high) = facts.bounds[1 - i];
        let (mut lo, mut hi) = (i128::from(range.lo), i128::from(range.hi));
        match (op, truth) {
            ("==", true) | ("!=", false) => {
                lo = lo.max(i128::from(low));
                hi = hi.min(i128::from(high));
            }
            ("!=", true) | ("==", false) => {
                if low == high {
                    lo += i128::from(range.lo == low);
                    hi -= i128::from(range.hi == low);
                }
            }
            _ => {
                let below = matches!(op, "<" | "<=") ^ !truth ^ (i == 1);
                let strict = matches!(op, "<" | ">") == truth;
                if below {
                    hi = hi.min(i128::from(high) - i128::from(strict));
                } else {
                    lo = lo.max(i128::from(low) + i128::from(strict));
                }
            }
        }
        if lo > hi {
            state.dead = true;
        } else {
            range.lo = lo as u64;
            range.hi = hi as u64;
        }
    }
}

fn refine<'s>(nodes: &[Expression<'s>], state: &mut State<'s>, cond: Id, truth: bool) {
    let expr = &nodes[cond];
    match expr.kind {
        Expr::Not(id) => return refine(nodes, state, id, !truth),
        Expr::Constant(v, ty) if ty.width == 1 => {
            state.dead |= v != u64::from(truth);
            return;
        }
        Expr::Choice(..) | Expr::Select(..) => {
            if let Some(flag) = single_flag(nodes, cond) {
                return refine(nodes, state, flag, truth);
            }
            // A when or comparison with true/false consumed a materialized condition.
            if let Some(facts) = state.consequences(nodes, cond, truth) {
                for fact in facts {
                    refine(nodes, state, fact.condition, fact.truth);
                }
            }
            return;
        }
        Expr::Name => {
            if let Some(value) = state.scalars.get_mut(expr.at.text)
                && value.w == 1
            {
                let expected = u64::from(truth);
                if (value.lo..=value.hi).contains(&expected) {
                    value.lo = expected;
                    value.hi = expected;
                } else {
                    state.dead = true;
                }
                if let Some(test) = state.saved.get(expr.at.text)
                    && let Some(row) = &test.outcomes[usize::from(truth)]
                {
                    let facts = Rc::clone(row);
                    for fact in facts.iter() {
                        refine(nodes, state, fact.condition, fact.truth);
                    }
                }
            }
            return;
        }
        _ => {}
    }
    if let Some((id, bit)) = flags::compared(nodes, cond, truth) {
        return refine(nodes, state, id, bit);
    }
    if matches!(expr.kind, Expr::Either(..)) {
        patterns::refine(nodes, state, cond, truth);
        return;
    }
    if let Expr::Interval(span) = &expr.kind {
        if let Some(value) = state.place(nodes, span.value)
            && let Some((first, last)) = span.ordered(value.w, value.domain)
        {
            if truth != span.negative {
                if last < value.lo || first > value.hi {
                    state.dead = true;
                } else {
                    value.lo = value.lo.max(first);
                    value.hi = value.hi.min(last);
                }
            } else {
                // If both sides remain possible their hull is unchanged.
                match (value.lo < first, value.hi > last) {
                    (false, false) => {
                        // Still check the arm, without granting new facts
                        // about a divisor from an empty intersection.
                        state.dead = true;
                        return;
                    }
                    (false, true) => value.lo = value.lo.max(last + 1),
                    (true, false) => value.hi = value.hi.min(first - 1),
                    (true, true) => {}
                }
                if signed(value.domain) {
                    if span.first <= 0 && span.last >= 0 {
                        value.excluded |= integers::ZERO;
                    }
                    if span.first <= -1 && span.last >= -1 {
                        value.excluded |= integers::MINUS_ONE;
                    }
                }
            }
        }
        return;
    }
    if let Expr::Is(inner, domain, negative) = expr.kind {
        if let Some(scalar) = state.place(nodes, inner)
            && scalar.domain.is_none()
        {
            if truth != negative {
                scalar.cast = Some(domain);
            } else if scalar.cast == Some(domain) {
                state.dead = true;
            }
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
    let (subject, value) = match (literal(&nodes[a]), literal(&nodes[b])) {
        (_, Some(k)) => (a, k),
        (Some(k), _) => {
            op = match op {
                "<" => ">",
                ">" => "<",
                "<=" => ">=",
                ">=" => "<=",
                v => v,
            };
            (b, k)
        }
        _ => {
            state.order(&nodes[a], &nodes[b], op, truth);
            if let Some(pair) = state.compared.take()
                && pair.id == cond
            {
                refine_pair(nodes, state, [a, b], op, truth, pair);
                state.extent(nodes, a, b, op, truth);
            }
            return;
        }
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
    let Some(range) = state.place(nodes, subject) else {
        refine_mask(nodes, state, subject, op, value);
        return;
    };
    if floating(range.domain) {
        return;
    }
    // Intersect in i128 to handle an empty edge at 0 or u64::MAX without wrapping.
    let mut lo = i128::from(range.lo);
    let mut hi = i128::from(range.hi);
    let k = if signed(range.domain) {
        let literal = &nodes[if subject == a { b } else { a }];
        let raw = if matches!(literal.kind, Expr::Literal(_)) && literal.at.text == "-" {
            value.wrapping_neg() & mask(range.w)
        } else {
            value
        };
        i128::from(raw ^ numeric::sign(range.w))
    } else {
        i128::from(value)
    };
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
        if op == "!=" && signed(range.domain) {
            let zero = i128::from(numeric::sign(range.w));
            if k == zero {
                range.excluded |= integers::ZERO;
            } else if k == zero - 1 {
                range.excluded |= integers::MINUS_ONE;
            }
        }
    } else {
        state.dead = true;
    }
}

fn binary(at: Token<'_>, a: Range, b: Range) -> Result<Range> {
    if signed(a.domain) {
        return a.signed_binary(at, b);
    }
    if a.w == 1 && !matches!(at.text, "==" | "!=") {
        return Err(at.error(
            "E12",
            "boolean operands only support equality and logical operators",
        ));
    }
    let w = a.w;
    let overflow = || at.error("E16", format!("possible overflow in {} for u{w}", at.text));
    let (lo, hi) = match at.text {
        "/" | "%" if b.lo == 0 => return Err(at.error("E17", "divisor may be zero")),
        "/" | "%" => return Ok(a.quotient(b, at.text == "%")),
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
        "<<" => return Ok(a.shifted(b)),
        "&" => (0, a.hi.min(b.hi)),
        "|" | "^" | "+%" | "-%" | "*%" => return Ok(Range::full(w)),
        op if comparison(op) => return Ok(Range::full(1)),
        _ => unreachable!(),
    };
    if hi > mask(w) {
        return Err(overflow());
    }
    Ok(Range {
        lo,
        hi,
        ..Range::full(w)
    })
}

fn function_range<'s>(nodes: &[Expression<'s>], proc: &Procedure<'s>) -> Range {
    let result = Range {
        domain: proc.returns,
        ..Range::full(proc.result)
    };
    if proc.ensures.is_empty() {
        return result;
    }
    let mut state = State::default();
    state.scalars.insert("result", result);
    let mut pending = proc.ensures.clone();
    pending.reverse();
    while let Some(id) = pending.pop() {
        let node = &nodes[id];
        if let Expr::Interval(span) = &node.kind
            && matches!(nodes[span.value].kind, Expr::Name)
            && nodes[span.value].at.text == "result"
        {
            refine(nodes, &mut state, id, true);
        } else if let Expr::Binary(a, b) = node.kind {
            if node.at.text == "&&" {
                pending.extend([b, a]);
            } else if [a, b]
                .iter()
                .any(|&i| matches!(nodes[i].kind, Expr::Name) && nodes[i].at.text == "result")
            {
                refine(nodes, &mut state, id, true);
            }
        }
    }
    state.scalars["result"]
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
                    .map(|r| self.records[r].fields[i as usize].name.to_string())
                    .unwrap_or_else(|| i.to_string())
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn status(&self, code: u64) -> String {
        if signed(self.returns) {
            return (i128::from(code) - i128::from(numeric::sign(self.result))).to_string();
        }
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

    // Transfer only unconditional bounds on unsigned cells. Entry facts
    // are justified by the caller obligations, exit facts by a prior proof.
    fn contract_cells(
        &self,
        proc: &Procedure<'s>,
        clauses: &[Id],
    ) -> BTreeMap<(&'s str, u64), Range> {
        let mut facts = State::default();
        if !proc.effectful {
            return facts.cells;
        }
        let mut pending = clauses.to_vec();
        pending.reverse();
        while let Some(id) = pending.pop() {
            let test = &self.nodes[id];
            let (place, k) = if let Expr::Interval(span) = &test.kind {
                if span.first < 0 {
                    continue;
                }
                (span.value, span.last as u64)
            } else if let Expr::Binary(a, b) = test.kind {
                if test.at.text == "&&" {
                    pending.extend([b, a]);
                    continue;
                }
                if !comparison(test.at.text) {
                    continue;
                }
                let (place, bound) = if literal(&self.nodes[a]).is_some() {
                    (b, a)
                } else {
                    (a, b)
                };
                let Some(k) = literal(&self.nodes[bound]) else {
                    continue;
                };
                if self.nodes[bound].at.text == "-" {
                    continue;
                }
                (place, k)
            } else {
                continue;
            };
            let access = &self.nodes[place];
            let name = access.at.text;
            let Some((_, ty)) = proc
                .params
                .iter()
                .find(|(t, ty)| t.text == name && ty.mode == Mode::Edit)
            else {
                continue;
            };
            let (index, field) = match access.kind {
                Expr::Member(i) => (i, ty.element(self.records, i)),
                Expr::Index(i) | Expr::RowField(i, _) => {
                    let Some(n) = literal(&self.nodes[i]) else {
                        continue;
                    };
                    if n >= u64::from(ty.count) || self.nodes[i].at.text == "-" {
                        continue;
                    }
                    if let Expr::RowField(_, column) = access.kind {
                        let field = self.records[ty.record.expect("record block")].fields
                            [column as usize]
                            .ty;
                        (n * 64 + column, field)
                    } else {
                        (n, *ty)
                    }
                }
                _ => continue,
            };
            if field.domain.is_some() || k > mask(field.width) {
                continue;
            }
            facts
                .cells
                .entry((name, index))
                .or_insert_with(|| Range::full(field.width));
            refine(self.nodes, &mut facts, id, true);
        }
        facts.cells
    }

    fn procedure(&mut self, proc: &Procedure<'s>, target: Target) -> Result<()> {
        if proc.compute
            && proc
                .params
                .iter()
                .any(|(_, ty)| !matches!(ty.kind, Kind::Int | Kind::View))
        {
            return Err(proc
                .name
                .error("E18", "compute cannot share an atomic or linear protocol"));
        }
        if !proc.fp
            && (floating(proc.returns)
                || proc.params.iter().any(|(_, ty)| {
                    floating(ty.domain)
                        || ty.record.is_some_and(|id| {
                            self.records[id]
                                .fields
                                .iter()
                                .any(|f| floating(f.ty.domain))
                        })
                }))
        {
            return Err(proc
                .name
                .error("E18", "floating signature requires uses [fp]"));
        }
        if proc.fp
            && proc
                .params
                .iter()
                .any(|(_, ty)| !matches!(ty.kind, Kind::Int | Kind::View))
        {
            return Err(proc
                .name
                .error("E18", "fp cannot share an atomic or linear protocol"));
        }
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
            if proc.internal
                && ty.kind != Kind::Int
                && !(ty.kind == Kind::View
                    && (ty.mode == Mode::Loan || proc.effectful && ty.mode == Mode::Edit))
            {
                if proc.effectful {
                    return Err(name.error(
                        "E77",
                        "internal procedures accept words, loan and edit parameters",
                    ));
                }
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
                let key = if signed(self.returns) {
                    code ^ numeric::sign(self.result)
                } else {
                    code
                };
                self.success.insert(effect.name.text, key);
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
        for (&name, &(parent, ty)) in &proc.slices {
            let mut root = parent;
            while let Some(&(ancestor, _)) = proc.slices.get(root) {
                root = ancestor;
            }
            self.resources.insert(name, ty);
            if self.effects.contains(&("read", root)) {
                self.effects.insert(("read", name));
            }
            if ty.writable() && self.effects.contains(&("write", root)) {
                self.effects.insert(("write", name));
            }
        }
        let mut pending = proc.requires.clone();
        pending.reverse();
        while let Some(id) = pending.pop() {
            let node = &self.nodes[id];
            if matches!(node.kind, Expr::Is(..) | Expr::Interval(..)) {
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
        state.cells = self.contract_cells(proc, &proc.requires);
        self.block(state, &proc.body, proc.name, false)?;
        Ok(())
    }

    fn pair(
        &mut self,
        state: &mut State<'s>,
        left: Id,
        right: Id,
        expected: Option<u8>,
        domain: Option<usize>,
        depth: usize,
    ) -> Result<(Range, Range)> {
        if expected.is_none()
            && [left, right]
                .iter()
                .all(|&id| matches!(self.nodes[id].kind, Expr::Literal(_) | Expr::Decimal(_)))
            && [left, right]
                .iter()
                .any(|&id| matches!(self.nodes[id].kind, Expr::Decimal(_)))
        {
            return self.pair(state, left, right, Some(64), Some(numeric::F64), depth);
        }
        if expected.is_none()
            && [left, right]
                .iter()
                .all(|&id| matches!(self.nodes[id].kind, Expr::Literal(_)))
            && [left, right]
                .iter()
                .any(|&id| self.nodes[id].at.text == "-")
        {
            return self.pair(state, left, right, Some(64), Some(numeric::I64), depth);
        }
        if expected.is_none()
            && matches!(self.nodes[left].kind, Expr::Literal(_) | Expr::Decimal(_))
        {
            let b = self.value(state, right, None, depth)?;
            Ok((self.typed(state, left, Some(b.w), b.domain, depth)?, b))
        } else {
            let a = self.typed(state, left, expected, domain, depth)?;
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

    /// Reuse both successor slots across a chain. Returning whole States
    /// here would keep multiple copies live in every recursive debug frame.
    fn decision(
        &mut self,
        yes: &mut State<'s>,
        no: &mut State<'s>,
        id: Id,
        depth: usize,
    ) -> Result<()> {
        if !logical_test(self.nodes, id) {
            self.value(yes, id, Some(1), depth)?;
            no.clone_from(yes);
            refine(self.nodes, no, id, false);
            refine(self.nodes, yes, id, true);
            return Ok(());
        }
        let expr = &self.nodes[id];
        if depth >= MAX_DEPTH {
            return Err(expr.at.error("E90", "expression nesting limit exceeded"));
        }
        self.widths.record(id, 1, None);
        if let Expr::Not(inner) = expr.kind {
            self.decision(yes, no, inner, depth + 1)?;
            std::mem::swap(yes, no);
            return Ok(());
        }
        let Expr::Select(first, a, b) = expr.kind else {
            unreachable!("expected a logical selection")
        };
        let conjunction = expr.at.text == "&&";
        // The proof encoder uses the typed literal on the skipped arm.
        self.widths.record(if conjunction { b } else { a }, 1, None);
        self.decision(yes, no, first, depth + 1)?;
        let mut extra = State::default();
        if conjunction {
            self.decision(yes, &mut extra, a, depth + 1)?;
            self.join_outcome(no, extra, expr.at)
        } else {
            std::mem::swap(no, &mut extra);
            self.decision(&mut extra, no, b, depth + 1)?;
            self.join_outcome(yes, extra, expr.at)
        }
    }

    fn join_outcome(&self, path: &mut State<'s>, other: State<'s>, at: Token<'s>) -> Result<()> {
        path.join(&[path.clone(), other], at, self)
    }

    fn choice_value(
        &mut self,
        state: &mut State<'s>,
        id: Id,
        expected: Option<u8>,
        domain: Option<usize>,
        depth: usize,
    ) -> Result<Range> {
        let expr = &self.nodes[id];
        Ok(match &expr.kind {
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
                    if value.w == 1 {
                        state.update_flag(self.nodes, b.name.text, b.subject, value.w);
                    }
                    state.scalars.insert(b.name.text, value);
                }
                let result = self.typed(state, *tree, expected, domain, depth + 1)?;
                if let Some(b) = binding {
                    state.scalars.remove(b.name.text);
                    state.saved.remove(b.name.text);
                }
                result
            }
            Expr::Select(condition, left, right) => {
                if let Some(flag) = single_flag(self.nodes, id) {
                    let value = self.value(state, flag, Some(1), depth + 1)?;
                    for child in [*condition, *left, *right] {
                        self.widths.record(child, 1, None);
                    }
                    return Ok(value);
                }
                let mut yes = state.clone();
                let mut no = State::default();
                self.decision(&mut yes, &mut no, *condition, depth + 1)?;
                let (expected, domain) = if matches!(expr.at.text, "&&" | "||") {
                    (Some(1), None)
                } else {
                    (expected, domain)
                };
                let a = self.typed(&mut yes, *left, expected, domain, depth + 1)?;
                let b = self.typed(&mut no, *right, Some(a.w), a.domain, depth + 1)?;
                for (key, value) in &mut state.observed {
                    *value = yes.observed[key] & no.observed[key];
                }
                match (yes.dead, no.dead) {
                    (false, true) => a,
                    (true, false) => b,
                    _ => a.union(b),
                }
            }
            Expr::Either(left, right) => {
                self.value(state, *left, Some(1), depth + 1)?;
                self.value(state, *right, Some(1), depth + 1)?;
                Range::full(1)
            }
            _ => unreachable!("incorrect expression group"),
        })
    }

    fn conversion(&mut self, state: &mut State<'s>, id: Id, depth: usize) -> Result<Range> {
        let expr = &self.nodes[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Is(inner, domain, _) => {
                let width = self.domains[*domain].width;
                // Testing an already narrowed place still evaluates that
                // expression exactly once, with its normal access checks.
                let view = state.place(self.nodes, *inner).and_then(|v| v.cast);
                self.typed(state, *inner, Some(width), view, depth + 1)?;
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
                    lo: d.low,
                    hi: d.high,
                    ..Range::full(x.w)
                }
            }
            _ => unreachable!("incorrect expression group"),
        })
    }

    fn call_value(&mut self, state: &mut State<'s>, id: Id, depth: usize) -> Result<Range> {
        let expr = &self.nodes[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Reference(..) => {
                return Err(at.error("E77", "borrow is only valid as a call argument"));
            }
            Expr::Call(args) => {
                let callee = *self.functions.get(at.text).ok_or_else(|| {
                    if matches!(at.text, "reads" | "observed" | "before") {
                        return at.error("E70", "acquire history is available only in ensures");
                    }
                    at.error(
                        "E78",
                        format!("unknown or unavailable function {}", at.text),
                    )
                })?;
                let f = callee.procedure;
                if f.effectful
                    && (self.statement_rhs != Some(id)
                        || self.proc.internal && !self.proc.effectful)
                {
                    return Err(at.error("E77", "use an internal procedure as a complete binding, assignment or return in a proc"));
                }
                if f.fp && !self.proc.fp {
                    return Err(at.error("E18", "calling an fp function requires uses [fp]"));
                }
                if f.compute && !self.proc.compute {
                    return Err(
                        at.error("E21", "a call to a compute helper requires uses [compute]")
                    );
                }
                if f.params.len() != args.len() {
                    return Err(at
                        .error(
                            "E77",
                            format!("expected {} arguments, got {}", f.params.len(), args.len()),
                        )
                        .note(f.name, "declared here"));
                }
                let mut references = BTreeMap::<_, Vec<CallBorrow>>::new();
                let mut changes = Vec::new();
                for (id, (formal, ty)) in args.iter().zip(&f.params) {
                    if ty.kind == Kind::View {
                        let arg = &self.nodes[*id];
                        let mutable = ty.mode == Mode::Edit;
                        let message = if mutable {
                            "pass &mut object for an edit parameter"
                        } else {
                            "pass &object for a loan parameter"
                        };
                        let Expr::Reference(name, edit, row) = arg.kind else {
                            return Err(arg.at.error("E77", message));
                        };
                        if edit != mutable {
                            return Err(arg.at.error("E77", message));
                        }
                        let span = if let Some(position) = row {
                            let index = self.value(state, position, None, depth + 1)?;
                            if index.domain.is_some() {
                                return Err(
                                    name.error("E55", "a borrowed row needs an unsigned index")
                                );
                            }
                            if index.w == 1 {
                                return Err(name.error("E24", "a boolean cannot select a row"));
                            }
                            Some((index.lo, index.hi.saturating_add(1)))
                        } else {
                            None
                        };
                        let key = state.rights.range_access(
                            self.proc,
                            name,
                            if mutable { "write" } else { "loan" },
                            span,
                        )?;
                        let actual = self
                            .resources
                            .get(key.text)
                            .filter(|s| {
                                s.kind == Kind::View
                                    && (s.domain, s.record, s.width)
                                        == (ty.domain, ty.record, ty.width)
                            })
                            .ok_or_else(|| name.error("E77", "loan type or extent mismatch"))?;
                        if let Some((_, high)) = span {
                            if !actual.block || ty.record.is_none() || ty.block || ty.buffer {
                                return Err(name.error(
                                    "E77",
                                    "borrow one row of a block with the declared record type",
                                ));
                            }
                            if high > u64::from(actual.count) {
                                return Err(name.error(
                                    "E24",
                                    format!(
                                        "borrow index not proven within 0..{}",
                                        actual.count - 1
                                    ),
                                ));
                            }
                        } else if (actual.block, actual.buffer, actual.count)
                            != (ty.block, ty.buffer, ty.count)
                        {
                            return Err(name.error("E77", "loan type or extent mismatch"));
                        }
                        if mutable && !actual.writable() {
                            return Err(
                                name.error("E95", "exclusive call borrow needs a writable object")
                            );
                        }
                        let fields = f.write_fields(formal.text);
                        let earlier = references.entry(key.text).or_default();
                        for prior in earlier.iter() {
                            if !mutable && !prior.exclusive
                                || matches!((span,prior.span), (Some((a,b)),Some((c,d))) if b<=c || d<=a)
                            {
                                continue;
                            }
                            return Err(name
                                .error("E95", "overlapping arguments to a mutable call")
                                .note(prior.name, "first borrow here"));
                        }
                        earlier.push(CallBorrow {
                            name,
                            exclusive: mutable,
                            span,
                        });
                        if mutable {
                            changes.push((key.text, fields, span));
                        }
                        for mode in ["read", "write"] {
                            if (mode == if mutable { "write" } else { "read" }
                                || f.effects
                                    .iter()
                                    .any(|e| e.name.text == formal.text && e.at.text == mode))
                                && !self.effects.contains(&(mode, key.text))
                            {
                                return Err(name.error(
                                    "E21",
                                    format!("passing {} requires {mode}({})", name.text, key.text),
                                ));
                            }
                        }
                        if mutable
                            && let Some(allowed) = self.proc.write_fields(key.text)
                            && f.effects
                                .iter()
                                .any(|e| e.name.text == formal.text && e.at.text == "write")
                        {
                            let required = fields.unwrap_or_else(|| u64::MAX >> (64 - ty.count));
                            if required & !allowed != 0 {
                                return Err(name.error("E21", format!("call to {} may write outside the declared fields of {}", at.text, key.text))
                                    .note(*formal, "callee edit parameter"));
                            }
                        }
                        continue;
                    }
                    self.typed(state, *id, Some(ty.width), ty.domain, depth + 1)?;
                }
                for (root, fields, span) in changes {
                    state.cells.retain(|(alias, key), _| {
                        if self.proc.root(alias) != root {
                            return true;
                        }
                        // State::place reserves 64 keys per row regardless
                        // of the physical stride of the record.
                        let column = if let Some((lo, hi)) = span {
                            if !(lo..hi).contains(&(key / 64)) {
                                return true;
                            }
                            key % 64
                        } else {
                            *key
                        };
                        fields.is_some_and(|mask| mask & (1u64 << column) == 0)
                    });
                }
                if f.effectful {
                    for ((formal, index), range) in self.contract_cells(f, &f.ensures) {
                        let position = f.params.iter().position(|(t, _)| t.text == formal).unwrap();
                        let Expr::Reference(token, true, row) = self.nodes[args[position]].kind
                        else {
                            unreachable!("checked edit argument")
                        };
                        let index = if let Some(row) = row {
                            let Some(fixed) = literal(&self.nodes[row]) else {
                                continue;
                            };
                            fixed * 64 + index
                        } else {
                            index
                        };
                        state.cells.insert((token.text, index), range);
                    }
                }
                self.obligations |= !f.requires.is_empty();
                self.depth = self.depth.max(callee.depth + 1);
                self.work += 1 + callee.work;
                self.ledger.call(at, callee.work, callee.steps);
                if self.depth > cost::DEPTH || self.work as u64 > cost::limit(self.proc.compute) {
                    return Err(self.ledger.exceeded(
                        at,
                        self.proc.compute,
                        self.depth,
                        self.work as u64,
                        self.earlier,
                    ));
                }
                self.steps += callee.steps;
                if self.steps > cost::STEPS {
                    return Err(at.error("E81", "counted traversals exceed 16777216 steps"));
                }
                callee.result
            }
            _ => unreachable!("incorrect expression group"),
        })
    }

    fn lookup(
        &mut self,
        state: &mut State<'s>,
        id: Id,
        expected: Option<u8>,
        depth: usize,
    ) -> Result<Range> {
        let expr = &self.nodes[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Not(arg) => {
                let x = self.value(state, *arg, Some(1), depth + 1)?;
                Range {
                    lo: 1 - x.hi,
                    hi: 1 - x.lo,
                    ..Range::full(1)
                }
            }
            Expr::Prefix(_)
            | Expr::Outcome(_)
            | Expr::Old(_)
            | Expr::History(..)
            | Expr::Before(_) => {
                return Err(at.error("E70", "postcondition operator in executable code"));
            }
            Expr::Literal(k) => {
                let w = expected.unwrap_or(64);
                if w == 1 {
                    let mut err = at.error("E10", "expected bool, got an integer literal");
                    err.hint = Some("Use true or false, or compare the value explicitly.".into());
                    return Err(err);
                }
                if at.text == "-" || *k > mask(w) {
                    return Err(at.error("E10", "literal requires a fitting unsigned type"));
                }
                Range {
                    lo: *k,
                    hi: *k,
                    ..Range::full(w)
                }
            }
            Expr::Constant(value, ty) => Range {
                lo: if signed(ty.domain) {
                    *value ^ numeric::sign(ty.width)
                } else {
                    *value
                },
                hi: if signed(ty.domain) {
                    *value ^ numeric::sign(ty.width)
                } else {
                    *value
                },
                domain: ty.domain,
                ..Range::full(ty.width)
            },
            Expr::Code(inner) => {
                let x = self.value(state, *inner, None, depth + 1)?;
                if signed(x.domain) || floating(x.domain) {
                    return Err(at.error("E55", "numeric values are not nominal codes"));
                }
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
                state
                    .cells
                    .entry((expr.at.text, *index))
                    .or_insert(Range {
                        domain: field.domain,
                        ..Range::full(field.width)
                    })
                    .view()
            }
            Expr::Name => {
                let v = *state
                    .scalars
                    .get(at.text)
                    .ok_or_else(|| at.error("E13", "unknown scalar or attempted resource copy"))?;
                v.view()
            }
            Expr::Acquire(name) => Range::full(self.resource(*name, Kind::Signal, true)?.width),
            Expr::Index(index) | Expr::RowField(index, _) => {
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
                let (element, key) = if let Expr::RowField(_, field) = expr.kind {
                    let layout = &self.records[ty.record.expect("checked record block")];
                    (
                        layout.fields[field as usize].ty,
                        literal(&self.nodes[*index]).map(|k| k * 64 + field),
                    )
                } else {
                    (ty, literal(&self.nodes[*index]))
                };
                let initial = Range {
                    domain: element.domain,
                    ..Range::full(element.width)
                };
                if let Some(k) = key {
                    state
                        .cells
                        .entry((expr.at.text, k))
                        .or_insert(initial)
                        .view()
                } else {
                    initial
                }
            }
            _ => unreachable!("incorrect expression group"),
        })
    }

    fn packed_value(
        &mut self,
        state: &mut State<'s>,
        id: Id,
        expected: Option<u8>,
        depth: usize,
    ) -> Result<Range> {
        let expr = &self.nodes[id];
        let at = expr.at;
        Ok(match &expr.kind {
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
                    hi: (x.hi >> offset).min(mask(*length as u8)),
                    ..Range::full(x.w)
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
                    lo,
                    hi,
                    ..Range::full(*width)
                }
            }
            _ => unreachable!("incorrect expression group"),
        })
    }

    fn decimal_arms(&self, value: Id) -> bool {
        let Expr::Choice(_, tree) = self.nodes[value].kind else {
            return false;
        };
        let mut pending = vec![tree];
        while let Some(id) = pending.pop() {
            let e = &self.nodes[id];
            match e.kind {
                Expr::Select(_, left, right) => pending.extend([left, right]),
                Expr::Decimal(digits)
                    if crate::real::literal(digits, e.at.text == "-", 32).is_some() => {}
                _ => return false,
            }
        }
        true
    }

    fn expect_type(
        &self,
        state: &State<'s>,
        id: Id,
        range: Range,
        expected: Option<u8>,
        domain: Option<usize>,
    ) -> Result<()> {
        let at = self.nodes[id].at;
        let label = |d: Option<usize>, w: u8| {
            if w == 1 {
                return "bool".to_string();
            }
            d.map(|i| self.domains[i].name.to_string())
                .unwrap_or_else(|| format!("u{w}"))
        };
        if let Some(w) = expected
            && w != range.w
            && (w == 1 || range.w == 1)
        {
            let code = if domain == range.domain { "E12" } else { "E55" };
            let mut err = at.error(
                code,
                format!(
                    "expected {}, got {}",
                    label(domain, w),
                    label(range.domain, range.w)
                ),
            );
            err.hint = Some(
                if w == 1 {
                    "Use true or false, or compare the value explicitly."
                } else {
                    "Use when (flag) to select a result of the declared type."
                }
                .into(),
            );
            return Err(err);
        }
        if expected.is_some() && domain != range.domain {
            let mut err = at.error(
                "E55",
                format!(
                    "expected {}, got {}",
                    label(domain, expected.unwrap_or(0)),
                    label(range.domain, range.w)
                ),
            );
            for id in [domain, range.domain].into_iter().flatten() {
                if signed(Some(id)) || floating(Some(id)) {
                    continue;
                }
                let def = &self.domains[id];
                err = err.note(def.at, format!("domain {} declared here", def.name));
            }
            if domain == Some(numeric::F32)
                && matches!(self.nodes[id].kind, Expr::Name)
                && let Some(&declaration) = state.decimal_choices.get(at.text)
            {
                err = err.note(declaration, format!("{} has type f64 here", at.text));
                err.hint = Some(format!(
                    "The when literals defaulted to f64. Use 'let {}: float = when ...' to type the branches as f32.",
                    at.text
                ));
            } else if floating(domain) || floating(range.domain) {
                err.hint = Some("Match the numeric types explicitly. A floating conversion may round the value.".into());
            } else if err.notes.is_empty() {
                err.hint = Some(
                    "Use an integer conversion with a proven range or a typed fit with else."
                        .into(),
                );
            }
            return Err(err);
        }
        if let Some(w) = expected
            && range.w != w
        {
            return Err(at.error("E12", format!("expected {w} bits, got {}", range.w)));
        }

        Ok(())
    }
    fn check_binary(&self, state: &mut State<'s>, id: Id, a: Range, b: Range) -> Result<Range> {
        let at = self.nodes[id].at;
        let Expr::Binary(left, right) = &self.nodes[id].kind else {
            unreachable!("expected a binary expression")
        };
        if floating(a.domain) {
            if comparison(at.text) {
                return Ok(Range::full(1));
            }
            if !matches!(at.text, "+" | "-" | "*" | "/") {
                return Err(at.error("E12", "invalid floating operator"));
            }
            return Ok(Range {
                domain: a.domain,
                ..Range::full(a.w)
            });
        }
        if a.domain.is_some() && !signed(a.domain) && !matches!(at.text, "==" | "!=") {
            return Err(at.error("E55", "only nominal equality is allowed"));
        }
        let named = matches!(self.nodes[*left].kind, Expr::Name)
            && matches!(self.nodes[*right].kind, Expr::Name);
        let (x, y) = (self.nodes[*left].at.text, self.nodes[*right].at.text);
        let mut value = if at.text == "+"
            && named
            && a.domain.is_none()
            && let Some(bound) = state.sum_bound(x, y)
            && let Some(lo) = a.lo.checked_add(b.lo).filter(|&v| v <= bound)
        {
            Range {
                lo,
                hi: a.hi.saturating_add(b.hi).min(bound),
                ..Range::full(a.w)
            }
        } else if at.text == "-"
            && named
            && (x == y || state.pairs.contains(&(x, y, Relation::AtLeast)))
        {
            a.ordered_sub(
                at,
                b,
                x == y || state.pairs.contains(&(y, x, Relation::AtLeast)),
                state.pairs.contains(&(x, y, Relation::Greater)),
            )?
        } else if signed(a.domain)
            && matches!(at.text, "/" | "%")
            && named
            && state.pairs.contains(&(x, y, Relation::Division))
        {
            a.signed_div(at, b, true)?
        } else {
            binary(at, a, b)?
        };
        if value.w == 1
            && (a.domain.is_none() || signed(a.domain))
            && literal(&self.nodes[*left]).is_none()
            && literal(&self.nodes[*right]).is_none()
        {
            state.compared = Some(Compared {
                id,
                bounds: [(a.lo, a.hi), (b.lo, b.hi)],
            });
        }
        if at.text == "&" && a.domain.is_none() {
            for (word, bits) in [(a, *right), (b, *left)] {
                if let Some(k) = literal(&self.nodes[bits]) {
                    value.lo = word.ones & k;
                    value.hi = value.hi.min(k & !word.zeros);
                    break;
                }
            }
        }
        Ok(value)
    }

    fn fp_value(
        &mut self,
        state: &mut State<'s>,
        id: Id,
        domain: Option<usize>,
        depth: usize,
    ) -> Result<Range> {
        let expr = &self.nodes[id];
        let at = expr.at;
        let scalar = |d: usize| Range {
            domain: Some(d),
            ..Range::full(self.domains[d].width)
        };
        let bad = || at.error("E10", "floating literal out of range");
        match expr.kind {
            Expr::Decimal(digits) => {
                let ty = scalar(domain.filter(|_| floating(domain)).unwrap_or(numeric::F64));
                crate::real::literal(digits, at.text == "-", ty.w).ok_or_else(bad)?;
                Ok(ty)
            }
            Expr::Literal(k) => {
                if expr.induction.is_some() {
                    return Err(at.error("E55", "convert loop index explicitly"));
                }
                let ty = scalar(domain.expect("float context"));
                crate::real::integer(k, at.text == "-", ty.w).ok_or_else(bad)?;
                Ok(ty)
            }
            Expr::Floating(inner) => {
                let dest = numeric::builtin(at.text);
                let hint = if dest.is_some() {
                    dest.filter(|_| matches!(self.nodes[inner].kind, Expr::Decimal(_)))
                } else {
                    domain.filter(|_| floating(domain))
                };
                let x = self.typed(
                    state,
                    inner,
                    hint.map(|d| self.domains[d].width),
                    hint,
                    depth + 1,
                )?;
                if let Some(target) = dest {
                    if x.w == 1 || (x.domain.is_some() && !signed(x.domain) && !floating(x.domain))
                    {
                        return Err(at.error("E55", "floating conversion requires a number"));
                    }
                    return Ok(scalar(target));
                }
                if !floating(x.domain) {
                    return Err(at.error("E12", "floating operand required"));
                }
                if crate::real::classifier(at.text) {
                    Ok(Range::full(1))
                } else {
                    Ok(x.signed_full())
                }
            }
            _ => unreachable!("expected a floating expression"),
        }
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
            Expr::Convert(inner, dest) => {
                let x = self.value(state, *inner, None, depth + 1)?;
                x.convert(at, *dest, false, &self.nodes[*inner])?
            }
            Expr::Fits(..) => return Err(at.error("E70", "contract predicate in executable code")),
            Expr::Floating(_) | Expr::Decimal(_) => self.fp_value(state, id, domain, depth)?,
            Expr::Literal(_) if floating(domain) => self.fp_value(state, id, domain, depth)?,
            Expr::Literal(k) if signed(domain) || (at.text == "-" && expected.is_none()) => {
                let width = expected.unwrap_or(64);
                let raw = numeric::literal(at, *k, width)
                    .ok_or_else(|| at.error("E10", "signed literal out of range"))?;
                let key = raw ^ numeric::sign(width);
                Range {
                    lo: key,
                    hi: key,
                    domain: domain.or(Some(numeric::I64)),
                    ..Range::full(width)
                }
            }
            Expr::Neg(inner) => {
                let x = self.typed(
                    state,
                    *inner,
                    expected,
                    domain.filter(|_| signed(domain) || floating(domain)),
                    depth + 1,
                )?;
                if floating(x.domain) {
                    x.signed_full()
                } else if !signed(x.domain) {
                    return Err(at.error("E12", "unary minus requires a signed operand"));
                } else {
                    x.negate(at)?
                }
            }
            Expr::Choice(..) | Expr::Select(..) | Expr::Either(..) => {
                self.choice_value(state, id, expected, domain, depth)?
            }
            Expr::Interval(span) => {
                let x = self.value(state, span.value, None, depth + 1)?;
                if x.w == 1 || floating(x.domain) {
                    return Err(at.error("E12", "range membership requires an integer"));
                }
                if x.domain.is_some() && !signed(x.domain) {
                    return Err(at.error("E55", "use the underlying integer for range membership"));
                }
                if span.ordered(x.w, x.domain).is_none() {
                    return Err(at.error("E10", "range endpoint outside the tested integer type"));
                }
                Range::full(1)
            }
            Expr::Is(..) | Expr::Wrap(..) | Expr::Unbox(..) => self.conversion(state, id, depth)?,
            Expr::Reference(..) | Expr::Call(..) => self.call_value(state, id, depth)?,
            Expr::Literal(..)
            | Expr::Constant(..)
            | Expr::Code(..)
            | Expr::Member(..)
            | Expr::RowField(..)
            | Expr::Name
            | Expr::Acquire(..)
            | Expr::Index(..)
            | Expr::Prefix(_)
            | Expr::Outcome(..)
            | Expr::History(..)
            | Expr::Before(..)
            | Expr::Not(..)
            | Expr::Old(..) => self.lookup(state, id, expected, depth)?,
            Expr::Bits { .. } | Expr::Pack { .. } => {
                self.packed_value(state, id, expected, depth)?
            }
            Expr::Binary(left, right) => {
                let context = if comparison(at.text) { None } else { expected };
                let numeric = if (signed(domain) || floating(domain)) && context.is_some() {
                    domain
                } else {
                    None
                };
                let (a, b) = self.pair(state, *left, *right, context, numeric, depth + 1)?;
                self.check_binary(state, id, a, b)?
            }
        };
        if floating(range.domain) && !self.proc.fp {
            return Err(at.error("E18", "floating expression requires uses [fp]"));
        }
        self.expect_type(state, id, range, expected, domain)?;
        self.widths.record(id, range.w, range.domain);
        Ok(range)
    }

    fn straight_line(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<()> {
        let at = stmt.at;
        match &stmt.kind {
            Stmt::Move(source, dest) => {
                state
                    .rights
                    .change(self.proc, &self.resources, *source, Some(*dest), "move")?;
                state.invalidate(self.proc, source.text);
            }
            Stmt::Drop(name) => {
                state
                    .rights
                    .change(self.proc, &self.resources, *name, None, "drop")?;
                state.invalidate(self.proc, name.text);
            }
            Stmt::Store(name, index, value, address) => {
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
                if let StoreIndex::BufferRow(row) = address {
                    let r = self.value(state, *row, None, 0)?;
                    if r.domain.is_some() {
                        return Err(name.error("E55", "buffer store needs an unsigned index"));
                    }
                    if !ty.buffer || r.w == 1 || r.hi >= u64::from(ty.count) {
                        return Err(name.error("E24", "buffer store index not proved in bounds"));
                    }
                }
                if *index >= ty.cells(self.records) {
                    return Err(at.error("E24", "store outside object"));
                }
                if let Some(mask) = self.proc.write_fields(name.text)
                    && mask & (1u64 << index) == 0
                {
                    let label = ty.cell_label(self.records, name.text, *index as usize);
                    return Err(name.error(
                        "E21",
                        format!("write to {label} is outside the declared fields"),
                    ));
                }
                let field = ty.element(self.records, *index);
                self.typed(state, *value, Some(field.width), field.domain, 0)?;
                if ty.record.is_some() && !ty.block && !ty.buffer {
                    // A fixed record has a disjoint range for every member.
                    // Forget that member through every alias of this owner.
                    state.cells.retain(|(alias, member), _| {
                        self.proc.root(alias) != name.text || member != index
                    });
                } else {
                    state.invalidate(self.proc, name.text);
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
                if !state.mutable.contains_key(name.text) {
                    return Err(at.error("E82", format!("{} is not mutable", name.text)));
                }
                let old = state.scalars[name.text];
                let rhs = &self.nodes[*id];
                if old.w == 1
                    && matches!(rhs.kind, Expr::Binary(..))
                    && !comparison(rhs.at.text)
                    && !matches!(rhs.at.text, "&&" | "||")
                {
                    return Err(name.error(
                        "E82",
                        "a bool cannot receive an arithmetic or bitwise update",
                    ));
                }
                let r = self.typed(state, *id, Some(old.w), old.domain, 0)?;
                state.update_flag(self.nodes, name.text, *id, r.w);
                state.scalars.insert(name.text, r);
            }
            Stmt::Let {
                mutable,
                name,
                annotation,
                value,
            } => {
                self.fresh(state, *name)?;
                let range = self.typed(
                    state,
                    *value,
                    annotation.map(|ty| ty.width),
                    annotation.and_then(|ty| ty.domain),
                    0,
                )?;
                if !*mutable
                    && matches!(self.nodes[*value].kind, Expr::Name)
                    && let Some(row) = state.sums.get(self.nodes[*value].at.text)
                {
                    state.sums.insert(name.text, Rc::clone(row));
                }
                if *mutable {
                    state.mutable.insert(name.text, Rc::new(()));
                    self.widths
                        .bind_mutable(*value, Type::scalar(range.w, range.domain));
                } else if annotation.is_none()
                    && range.domain == Some(numeric::F64)
                    && self.decimal_arms(*value)
                {
                    state.decimal_choices.insert(name.text, *name);
                }
                if range.w == 1 {
                    state.update_flag(self.nodes, name.text, *value, range.w);
                }
                state.scalars.insert(name.text, range);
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
                self.typed(state, *value, Some(field.width), field.domain, 0)?;
                *state.pending.get_mut(slot.text).expect("slot") |= bit;
            }
            _ => unreachable!("not a straight-line statement"),
        }
        Ok(())
    }

    fn terminal(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<()> {
        let at = stmt.at;
        match &stmt.kind {
            Stmt::Return(id) => {
                state.rights.complete(self.proc, at)?;
                if !self.linear.is_empty() {
                    let mut err = at.error("E30", "live linear resource on return");
                    for &name in &self.linear {
                        err = err.note(self.parameter(name), format!("{name} has no disposition"));
                    }
                    return Err(err);
                }
                self.typed(state, *id, Some(self.result), self.returns, 0)?;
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
                            err = err
                                .note(self.parameter(name), format!("position {}: {name}", i + 1));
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
                let r = self.typed(state, *result, Some(self.result), self.returns, 0)?;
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
                            && state.observed[slot.text] != mask(ty.count as u8)
                        {
                            let missing = self.fields(slot.text, !state.observed[slot.text]);
                            return Err(op.error("E38", format!("receipt fields not read on every live path [{missing}] in {}",slot.text))
                                    .note(self.parameter(slot.text),"receipt declared here"));
                        }
                        if ty.kind == Kind::Slot && state.pending[slot.text] != mask(ty.count as u8)
                        {
                            let missing = self.fields(slot.text, !state.pending[slot.text]);
                            return Err(op
                                .error(
                                    "E32",
                                    format!("uninitialized fields [{missing}] in {}", slot.text),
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
            }
            _ => unreachable!("not a terminal statement"),
        }
        Ok(())
    }

    fn checked_operands(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<Range> {
        let at = stmt.at;
        let Stmt::Checked {
            name,
            annotation,
            left,
            right,
            ..
        } = &stmt.kind
        else {
            unreachable!("expected checked operation")
        };
        self.fresh(state, *name)?;
        if matches!(at.text, "offset_checked" | "distance_checked") {
            let a = self.value(state, *left, None, 0)?;
            if !a.domain.is_some_and(|id| self.domains[id].address) {
                return Err(self.nodes[*left]
                    .at
                    .error("E58", "expected a typed address"));
            }
            let offset = at.text == "offset_checked";
            let domain = if offset { a.domain } else { None };
            self.typed(
                state,
                *right,
                Some(a.w),
                if offset { None } else { a.domain },
                0,
            )?;
            if annotation.is_some_and(|ty| ty.width != a.w || ty.domain != domain) {
                return Err(name.error("E58", "incorrect address operation result type"));
            }
            return Ok(Range {
                domain,
                ..Range::full(a.w)
            });
        }
        let domain = annotation.and_then(|ty| ty.domain);
        if domain.is_some() && !signed(domain) {
            return Err(at.error("E55", "integer required"));
        }
        let (a, b) = self.pair(
            state,
            *left,
            *right,
            annotation.map(|ty| ty.width),
            domain,
            0,
        )?;
        if signed(a.domain) {
            return if matches!(at.text, "div_checked" | "rem_checked") {
                a.signed_div(at, b, true)
            } else {
                Ok(a.checked_interval(at.text, b))
            };
        }
        if a.domain.is_some() {
            return Err(at.error("E55", "integer required"));
        }
        if a.w == 1 {
            return Err(at.error("E12", "integer operand required"));
        }
        if matches!(at.text, "div_checked" | "rem_checked") {
            return Ok(a.quotient(b, at.text == "rem_checked"));
        }
        Ok(a.checked_interval(at.text, b))
    }

    fn retry(
        &mut self,
        state: &mut State<'s>,
        at: Token<'s>,
        attempts: &[Attempt<'s>],
        exhausted: Token<'s>,
        failure: &Block<'s>,
    ) -> Result<()> {
        let mut current = state.clone();
        let mut exits = Vec::with_capacity(attempts.len());
        for step in attempts {
            let mut end = self
                .block(current, &step.body, at, true)?
                .ok_or_else(|| step.test.error("E34", "unreachable retry condition"))?;
            let mut stop = State::default();
            self.decision(&mut end, &mut stop, step.condition, 0)?;
            exits.push(stop);
            current = state.clone();
            current.join(&[end], step.test, self)?;
        }
        self.block(current, failure, exhausted, false)?;
        state.join(&exits, at, self)?;

        Ok(())
    }

    // Keep distinct branch states out of the hot recursive block frame.
    fn scope(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<bool> {
        let at = stmt.at;
        let Stmt::Scope {
            borrow,
            index,
            body,
            discard,
        } = &stmt.kind
        else {
            unreachable!("wrong block kind")
        };
        if let Some(key) = index {
            self.fresh(state, key.index)?;
        }
        let old = (self.obligations, self.depth, self.work, self.steps);
        let sites = self.ledger.len();
        let mut child = state.clone();
        if let Some(binding) = borrow {
            child.rights.change(
                self.proc,
                &self.resources,
                binding.0,
                Some(binding.1),
                at.text,
            )?;
            if at.text == "edit" {
                child.invalidate(self.proc, binding.0.text);
            }
        }
        let end = self.block(child, body, at, true)?;
        if *discard {
            (self.obligations, self.depth, self.work, self.steps) = old;
            self.ledger.truncate(sites);
        } else if let Some(mut live) = end {
            if let Some(binding) = borrow {
                live.rights.end();
                live.cells.retain(|(name, _), _| *name != binding.1.text);
            }
            state.join(&[live], at, self)?;
        } else {
            return Ok(true);
        }
        Ok(false)
    }

    fn conditional(
        &mut self,
        state: &mut State<'s>,
        stmt: &Statement<'s>,
        can_continue: bool,
    ) -> Result<bool> {
        let at = stmt.at;
        let Stmt::If(cond, yes, no) = &stmt.kind else {
            unreachable!("wrong block kind")
        };
        let mut positive = state.clone();
        let mut negative = State::default();
        self.decision(&mut positive, &mut negative, *cond, 0)?;
        let mut live = Vec::new();

        for (path, branch) in [(&mut positive, yes), (&mut negative, no)] {
            if let Some(output) = self.block(std::mem::take(path), branch, at, can_continue)? {
                live.push(output);
            }
        }
        if live.is_empty() {
            return Ok(true);
        } else {
            state.join(&live, at, self)?;
        }
        Ok(false)
    }

    fn fallible_operands(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<Range> {
        if let Stmt::Fit {
            name, source, dest, ..
        } = &stmt.kind
        {
            self.fresh(state, *name)?;
            let x = self.value(state, *source, None, 0)?;
            x.convert(stmt.at, *dest, true, &self.nodes[*source])
        } else {
            self.checked_operands(state, stmt)
        }
    }

    fn remember_success(&self, state: &mut State<'s>, stmt: &Statement<'s>, result: Range) {
        let Stmt::Checked { left, right, .. } = &stmt.kind else {
            return;
        };
        let at = stmt.at;
        if at.text == "sub_checked" && result.domain.is_none() {
            state.order(&self.nodes[*left], &self.nodes[*right], ">=", true);
        }
        if matches!(at.text, "div_checked" | "rem_checked")
            && let Some(place) = state.place(self.nodes, *right)
        {
            if signed(place.domain) {
                place.excluded |= integers::ZERO;
                let pair = (self.nodes[*left].at.text, self.nodes[*right].at.text);
                if matches!(self.nodes[*left].kind, Expr::Name)
                    && matches!(self.nodes[*right].kind, Expr::Name)
                    && !state.mutable.contains_key(pair.0)
                    && !state.mutable.contains_key(pair.1)
                {
                    state.pairs.insert((pair.0, pair.1, Relation::Division));
                }
            } else if place.hi != 0 {
                place.lo = place.lo.max(1);
            }
        }
    }

    fn open_slice(&mut self, state: &mut State<'s>, at: Token<'s>, part: &Slice<'s>) -> Result<()> {
        let (root, ty) = self.proc.slices[part.name.text];
        let parent = self.resources[root];
        if ty.writable() && !parent.writable() {
            return Err(part
                .source
                .error("E95", "slice_mut needs an exclusive backing object"));
        }
        let mode = if ty.writable() { "write" } else { "read" };
        if !self.effects.contains(&(mode, root)) {
            return Err(part
                .source
                .error("E21", format!("missing effect {mode}({root})")));
        }
        let range = self.value(state, part.offset, None, 0)?;
        if range.domain.is_some() || !matches!(range.w, 32 | 64) {
            return Err(self.nodes[part.offset]
                .at
                .error("E55", "slice offset must be u32 or u64"));
        }
        let last = u64::from(parent.count - ty.count);
        if let Some(failure) = &part.failure {
            self.block(state.clone(), failure, at, false)?;
            if range.lo > last {
                state.dead = true;
            }
        } else if range.hi > last {
            return Err(self.nodes[part.offset].at.error(
                "E24",
                "slice offset is not proved in bounds, add an else exit",
            ));
        }
        state.rights.region(
            self.proc,
            part.source,
            part.name,
            range.lo.min(last),
            range.hi.min(last),
        )?;
        if ty.writable() {
            state.invalidate(self.proc, root);
        }
        state.invalidate(self.proc, part.name.text);
        Ok(())
    }

    fn refine_invariant(&self, state: &mut State<'s>, clauses: &[Id]) {
        let mut pending: Vec<_> = clauses.iter().copied().rev().collect();
        while let Some(id) = pending.pop() {
            let expr = &self.nodes[id];
            if let Expr::Interval(span) = &expr.kind
                && matches!(self.nodes[span.value].kind, Expr::Name)
            {
                refine(self.nodes, state, id, true);
                continue;
            }
            let Expr::Binary(a, b) = expr.kind else {
                continue;
            };
            if expr.at.text == "&&" {
                pending.extend([b, a]);
                continue;
            }
            if !comparison(expr.at.text) {
                continue;
            }
            let lookup = |key: Id| {
                matches!(self.nodes[key].kind, Expr::Name)
                    .then(|| state.scalars.get(self.nodes[key].at.text).copied())
                    .flatten()
            };
            match (lookup(a), lookup(b)) {
                (Some(x), Some(y))
                    if x.domain.is_none() && y.domain.is_none() && x.w == y.w && x.w != 1 =>
                {
                    state.compared = Some(Compared {
                        id,
                        bounds: [(x.lo, x.hi), (y.lo, y.hi)],
                    });
                    refine(self.nodes, state, id, true);
                }
                (Some(_), _) if literal(&self.nodes[b]).is_some() => {
                    refine(self.nodes, state, id, true)
                }
                (_, Some(_)) if literal(&self.nodes[a]).is_some() => {
                    refine(self.nodes, state, id, true)
                }
                _ => {}
            }
        }
    }

    fn traversal(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<()> {
        let Stmt::Walk {
            index,
            count,
            body,
            contract,
        } = &stmt.kind
        else {
            unreachable!()
        };
        let at = stmt.at;
        if self
            .params
            .iter()
            .any(|(_, ty)| !matches!(ty.kind, Kind::Int | Kind::View))
        {
            return Err(at.error(
                "E80",
                "counted traversals require a computational procedure",
            ));
        }
        self.fresh(state, *index)?;
        let stop = contract.as_ref().and_then(|c| c.bound).map_or_else(
            || Range {
                lo: u64::from(*count),
                hi: u64::from(*count),
                ..Range::full(32)
            },
            |t| state.scalars[t.text],
        );
        if stop.w != 32 || stop.domain.is_some() || stop.hi > u64::from(*count) {
            return Err(at.error("E83", "induction needs a u32 upper bound within its limit"));
        }
        let mut inner = state.clone();
        inner.cells.retain(|(name, member), _| {
            self.proc
                .write_fields(name)
                .is_some_and(|mask| mask & (1u64 << member) == 0)
        });
        inner.compared = None;
        for name in state.mutable.keys() {
            let old = state.scalars[name];
            inner.forget_flag(name);
            inner.scalars.insert(
                name,
                Range {
                    domain: old.domain,
                    ..Range::full(old.w)
                },
            );
        }
        inner.scalars.insert(
            index.text,
            Range {
                hi: stop.hi.saturating_sub(1),
                ..Range::full(32)
            },
        );
        let exit = if let Some(spec) = contract {
            self.obligations = true;
            let captures = inner
                .scalars
                .iter()
                .filter(|(name, _)| !name.starts_with('$'))
                .map(|(name, v)| (name.to_string(), Type::scalar(v.w, v.domain)))
                .collect();
            self.widths.heads.insert(spec.clauses[0], captures);
            let mut out = inner.clone();
            out.scalars.insert(
                index.text,
                Range {
                    lo: stop.lo,
                    hi: stop.hi,
                    ..Range::full(32)
                },
            );
            inner.dead |= stop.hi == 0;
            if let Some(bound) = spec.bound
                && let Some(row) = state.sums.get(bound.text)
            {
                let below = row
                    .iter()
                    .filter_map(|(&k, &end)| end.checked_sub(1).map(|v| (k, v)))
                    .collect();
                inner.sums.insert(index.text, Rc::new(below));
            }
            self.refine_invariant(&mut inner, &spec.clauses);
            self.refine_invariant(&mut out, &spec.clauses);
            Some(out)
        } else {
            None
        };
        let (work, steps) = (self.work, self.steps);
        let start = self.ledger.open(at);
        let Some(end) = self.block(inner, body, at, true)? else {
            return Err(at.error(
                "E80",
                "counted traversal needs a path to the next iteration",
            ));
        };
        if !state.rights.compatible(&end.rights) {
            return Err(at.error("E95", "ownership must be restored on each iteration"));
        }
        let calls = (work as u64) + u64::from(*count) * (self.work - work) as u64;
        self.ledger.close(start, *count);
        if calls > cost::limit(self.proc.compute) {
            return Err(self.ledger.exceeded(
                at,
                self.proc.compute,
                self.depth,
                calls,
                self.earlier,
            ));
        }
        self.work = calls as usize;
        self.steps = steps + u64::from(*count) * (1 + self.steps - steps);
        if self.steps > cost::STEPS {
            return Err(at.error("E81", "counted traversals exceed 16777216 steps"));
        }
        state.join(&[exit.unwrap_or(end)], at, self)
    }

    // Keep branch snapshots out of the recursive block frame. A deeply
    // nested error arm can itself end with a maximum-depth expression.
    fn guard_arm(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<()> {
        let Stmt::Guard(cond, failure) = &stmt.kind else {
            unreachable!()
        };
        let mut other = State::default();
        self.decision(state, &mut other, *cond, 0)?;
        self.block(other, failure, stmt.at, false)?;
        Ok(())
    }

    fn fallible_arm(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<()> {
        let (Stmt::Fit { name, failure, .. } | Stmt::Checked { name, failure, .. }) = &stmt.kind
        else {
            unreachable!()
        };
        let result = self.fallible_operands(state, stmt)?;
        self.block(state.clone(), failure, stmt.at, false)?;
        self.remember_success(state, stmt, result);
        state.scalars.insert(name.text, result);
        Ok(())
    }

    fn block(
        &mut self,
        mut state: State<'s>,
        body: &Block<'s>,
        origin: Token<'s>,
        fallthrough: bool,
    ) -> Result<Option<State<'s>>> {
        let mut done = false;
        let mut opened = Vec::new();
        for (position, stmt) in body.iter().enumerate() {
            let at = stmt.at;
            self.statement_rhs = match &stmt.kind {
                Stmt::Let { value, .. } | Stmt::Assign(_, value) | Stmt::Return(value) => {
                    Some(*value)
                }
                _ => None,
            };
            if done {
                return Err(at.error("E34", "statement after terminal operation"));
            }
            match &stmt.kind {
                Stmt::Slice(part) => {
                    self.open_slice(&mut state, at, part)?;
                    opened.push(part.name);
                }
                Stmt::Walk { .. } => self.traversal(&mut state, stmt)?,
                Stmt::Scope { .. } => done = self.scope(&mut state, stmt)?,
                Stmt::Retry {
                    attempts,
                    exhausted,
                    failure,
                    ..
                } => {
                    self.retry(&mut state, at, attempts, *exhausted, failure)?;
                }
                Stmt::Fit { .. } | Stmt::Checked { .. } => self.fallible_arm(&mut state, stmt)?,
                Stmt::Guard(..) => self.guard_arm(&mut state, stmt)?,
                Stmt::If(..) => {
                    done = self.conditional(
                        &mut state,
                        stmt,
                        fallthrough || position + 1 < body.len(),
                    )?
                }
                Stmt::Return(_) | Stmt::Finish { .. } => {
                    self.terminal(&mut state, stmt)?;
                    done = true;
                }
                Stmt::Move(..)
                | Stmt::Drop(..)
                | Stmt::Store(..)
                | Stmt::Assign(..)
                | Stmt::Limit(..)
                | Stmt::Let { .. }
                | Stmt::Stage { .. } => self.straight_line(&mut state, stmt)?,
            }
        }
        if done {
            Ok(None)
        } else if fallthrough {
            for name in opened.into_iter().rev() {
                if state.rights.live_region(name.text) {
                    state
                        .rights
                        .change(self.proc, &self.resources, name, None, "drop")?;
                    state.invalidate(self.proc, name.text);
                }
            }
            Ok(Some(state))
        } else {
            Err(origin.error(
                "E36",
                "all paths must return or resolve their linear resource",
            ))
        }
    }
}

#[cfg(test)]
mod shift_ranges {
    use super::{Range, mask};

    #[test]
    fn exact_intervals_including_wraps() {
        for w in 2..=5 {
            for lo in 0..=mask(w) {
                for hi in lo..=mask(w) {
                    let x = Range {
                        lo,
                        hi,
                        ..Range::full(w)
                    };
                    for c in 0..u64::from(w) {
                        for d in c..u64::from(w) {
                            let y = x.shifted(Range {
                                lo: c,
                                hi: d,
                                ..Range::full(w)
                            });
                            let mut bounds = (mask(w), 0);
                            for n in c..=d {
                                for v in lo..=hi {
                                    let output = (v << n) & mask(w);
                                    bounds = (bounds.0.min(output), bounds.1.max(output));
                                    assert_eq!(y.zeros & output, 0);
                                }
                            }
                            assert_eq!((y.lo, y.hi), bounds);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn fixed_bits_move_with_the_value() {
        for w in [32, 64] {
            let x = Range {
                zeros: 1,
                ones: 2,
                ..Range::full(w)
            };
            let shift = x.shifted(Range {
                lo: 1,
                hi: 1,
                ..Range::full(w)
            });
            assert_eq!((shift.zeros, shift.ones), (3, 4));
            let dynamic = x.shifted(Range {
                lo: 2,
                hi: u64::from(w) - 1,
                ..Range::full(w)
            });
            assert_eq!((dynamic.zeros, dynamic.ones), (3, 0));
            assert_eq!(dynamic.hi, mask(w) - 3);
        }
    }
}
