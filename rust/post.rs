//! Independent weakest-exit checks over the typed source tree. No enumeration
//! of execution paths and no re-parsing of the Python CFG or LLVM IR.
use crate::ast::*;
use crate::lexer::Token;
use crate::numeric::{self, Widths, floating, signed};
mod float;
mod memory;
use crate::{MAX_DEPTH, Result, solver};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// A pre-loop word is identified by its binding, not by whether its SMT
/// expression happens to equal that of another binding on the current path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Origin<'s> {
    Fixed(u32),
    Parameter(usize),
    Captured(&'s str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Footprint<'s> {
    Whole,
    Prefix(Origin<'s>, u32),
    Members(u64),
}

impl Footprint<'_> {
    fn union(&mut self, other: Self) {
        if let (Self::Members(a), Self::Members(b)) = (*self, other) {
            *self = Self::Members(a | b);
        } else if *self != other {
            *self = Self::Whole;
        }
    }
}

impl Origin<'_> {
    fn term(self, state: &State<'_>) -> String {
        match self {
            Self::Fixed(n) => bv(u64::from(n), 64),
            Self::Parameter(i) => format!("((_ zero_extend 32) p{i})"),
            Self::Captured(name) => format!("((_ zero_extend 32) {})", state.names[name]),
        }
    }
}

#[cfg(feature = "research-prefix")]
#[path = "../verification/research/prefix_rule.rs"]
pub mod prefix_experiment;

#[derive(Clone)]
struct Cursor {
    count: String,
    last: String,
}

#[derive(Clone)]
struct MemoryCell {
    term: String,
    // An ordinary write always removes the provenance of the previous
    // version, even if the new value happens to be the same SMT term.
    branch: Option<(usize, bool)>,
}

impl MemoryCell {
    fn written(term: String) -> Self {
        Self { term, branch: None }
    }
}

#[derive(Clone, Default)]
struct State<'s> {
    cursors: BTreeMap<&'s str, Cursor>,
    memory: BTreeMap<(&'s str, u64), MemoryCell>,
    mutable: BTreeMap<&'s str, Type>,
    on: String,
    names: BTreeMap<&'s str, String>,
    staged: BTreeMap<(&'s str, u64), String>,
}

impl State<'_> {
    fn continue_from(&mut self, inner: Self) {
        self.on = inner.on;
        self.memory = inner.memory;
        self.staged = inner.staged;
        self.cursors = inner.cursors;
        for key in self.mutable.keys() {
            self.names.insert(key, inner.names[key].clone());
        }
    }
}

struct Exit<'s> {
    at: Token<'s>,
    path: State<'s>,
    result: String,
    literal_status: Option<u64>,
    actions: Vec<(&'s str, &'s str)>,
}

#[derive(Clone)]
struct Symbol {
    raw: String,
    ty: Type,
    defined: String,
}

impl Symbol {
    fn new(raw: String, ty: Type) -> Self {
        Self {
            raw,
            ty,
            defined: "true".into(),
        }
    }
}

/// A checked procedure. Only borrowed snapshots leave the owning module.
#[non_exhaustive]
pub struct Snapshot {
    pub name: String,
    pub count: usize,
    pub entry_requirements: usize,
    pub call_checks: usize,
    pub invariant_checks: usize,
    pub query: String,
}

impl Snapshot {
    pub fn logic(&self) -> &'static str {
        if self.query.starts_with("(set-logic QF_FPBV)") {
            "QF_FPBV"
        } else {
            "QF_BV"
        }
    }

    pub fn solver_queries(&self) -> usize {
        self.query.matches("(check-sat").count()
    }
}

enum Argument<'s> {
    Word(String),
    Buffer(&'s str, usize),
    Loan(Vec<String>, Option<Region<'s>>),
    Block(&'s str),
}

struct Edited {
    written: String,
    cells: Vec<String>,
}

struct Region<'s> {
    backing: &'s str,
    start: String,
    fixed: Option<u64>,
}

#[derive(Clone, Copy)]
struct BlockLoan<'s> {
    ty: Type,
    root: &'s str,
    diagnostic: Option<(usize, usize)>,
}

struct Call<'s> {
    at: Token<'s>,
    path: String,
    actual: Vec<Argument<'s>>,
    edits: BTreeMap<&'s str, Edited>,
    result: String,
    reads: usize,
}

struct Requirement<'s> {
    call_id: usize,
    at: Token<'s>,
    declaration: Token<'s>,
    number: usize,
    reads: usize,
}

struct InvariantCheck<'s> {
    clause: Id,
    member: Option<String>,
    at: Token<'s>,
    index: Token<'s>,
    label: String,
    symbol: String,
    phase: &'static str,
    number: usize,
    check: Symbol,
}

struct Acquisition<'s> {
    signal: &'s str,
    symbol: String,
    active: String,
    before: String,
    after: String,
}

// Keep short histories on the original scan, including reviewed proof files.
const MIN_PREFIX: usize = 8;

// On this prefix the j-th site's input is definitionally zero plus j.
// A different counter ends the prefix, including a sibling branch that
// may provide a second site for an index already seen.
fn fixed_prefix(reads: &[Acquisition<'_>], name: &str, width: u8) -> Vec<usize> {
    let zero = bv(0, width);
    let mut cursor = zero.as_str();
    let mut positions = Vec::new();
    for (i, site) in reads.iter().enumerate().filter(|(_, s)| s.signal == name) {
        if site.before != cursor {
            break;
        }
        positions.push(i);
        cursor = &site.after;
    }
    positions
}

struct RecordDifference<'s> {
    fields: (&'s str, u64, u64),
    old: bool,
    high: String,
    low: String,
}

struct Proof<'a, 's> {
    pending: Vec<Call<'s>>,
    arguments: BTreeMap<String, (usize, String)>,
    loans: BTreeMap<&'s str, (Type, Vec<String>)>,
    edits: BTreeMap<&'s str, Edited>,
    block_loans: BTreeMap<&'s str, BlockLoan<'s>>,
    regions: BTreeMap<&'s str, Region<'s>>,
    buffers: memory::Memory<'s>,
    obligations: Vec<Requirement<'s>>,
    bindings: BTreeMap<&'s str, Symbol>,
    program: &'a Program<'s>,
    proc: &'a Procedure<'s>,
    widths: &'a Widths,
    params: BTreeMap<&'s str, (usize, Type)>,
    input: BTreeMap<String, String>,
    signed_names: BTreeMap<String, u8>,
    boolean_names: BTreeSet<String>,
    float_names: BTreeMap<String, u8>,
    exits: Vec<Exit<'s>>,
    steps: Vec<String>,
    invariants: Vec<InvariantCheck<'s>>,
    fp_counters: Vec<(String, String)>,
    loop_names: Option<BTreeMap<String, Symbol>>,
    loop_memory: BTreeMap<(&'s str, u64), MemoryCell>,
    prefix_root: Option<Id>,
    ordinal_name: Option<&'s str>,
    selected_member: Option<String>,
    members: BTreeMap<usize, String>,
    // Scoped to the right-hand side of a lazy FP postcondition.
    status_filters: Vec<(u64, bool)>,
    quotients: BTreeMap<String, (u8, String, String)>,
    differences: BTreeMap<Id, RecordDifference<'s>>,
    fp_equalities: Vec<String>,
    zero_cases: Option<[String; 2]>,
    points: Option<float::Pointwise>,
    word_classes: bool,
    early_finite: bool,
    store_paths: BTreeMap<&'s str, Vec<String>>,
    unwritten: BTreeMap<&'s str, String>,
    serial: usize,
    reads: Vec<Acquisition<'s>>,
    cursors: BTreeMap<&'s str, Cursor>,
    selections: BTreeMap<(&'s str, String, bool), String>,
    prefixes: BTreeMap<&'s str, Vec<usize>>,
    indexed_history: bool,
    symbolic_product: bool,
    smt: String,
}

fn sort(width: u8) -> String {
    if width == 1 {
        "Bool".into()
    } else {
        format!("(_ BitVec {width})")
    }
}
fn bv(value: u64, width: u8) -> String {
    if width == 1 {
        return match value {
            0 => "false".into(),
            1 => "true".into(),
            _ => unreachable!("checked bool literal"),
        };
    }
    format!("(_ bv{value} {width})")
}

fn interval_term(span: &Interval, value: &str, w: u8, signed: bool) -> String {
    let first = bv(span.first as u64 & mask(w), w);
    let last = bv(span.last as u64 & mask(w), w);
    let kind = if signed { "s" } else { "u" };
    let inside = format!("(and (bv{kind}ge {value} {first}) (bv{kind}le {value} {last}))");
    if span.negative {
        format!("(not {inside})")
    } else {
        inside
    }
}
fn plain(width: u8) -> Type {
    Type::scalar(width, None)
}
fn bool_ty() -> Type {
    plain(1)
}
fn apply(op: &str, a: &str, b: &str) -> String {
    let func = match op {
        "+" | "+%" => "bvadd",
        "-" | "-%" => "bvsub",
        "*" | "*%" => "bvmul",
        "/" => "bvudiv",
        "%" => "bvurem",
        "&" => "bvand",
        "|" => "bvor",
        "^" => "bvxor",
        "<<" => "bvshl",
        ">>" => "bvlshr",
        "==" => "=",
        "!=" => "distinct",
        "<" => "bvult",
        ">" => "bvugt",
        "<=" => "bvule",
        ">=" => "bvuge",
        _ => unreachable!("checked AID operator"),
    };
    format!("({func} {a} {b})")
}
fn valid(op: &str, x: &str, y: &str, w: u8) -> String {
    match op {
        "/" | "%" => format!("(not (= {y} {}))", bv(0, w)),
        "+" => format!("(bvuge (bvadd {x} {y}) {x})"),
        "-" => format!("(bvuge {x} {y})"),
        "*" => format!(
            "(= ((_ extract {} {w}) (bvmul ((_ zero_extend {w}) {x}) ((_ zero_extend {w}) {y}))) {})",
            2 * w - 1,
            bv(0, w)
        ),
        "<<" | ">>" => format!("(bvult {y} {})", bv(w.into(), w)),
        _ => "true".into(),
    }
}
fn signed_apply(op: &str, a: &str, b: &str) -> String {
    let operator = match op {
        "/" => "bvsdiv",
        "%" => "bvsrem",
        ">>" => "bvashr",
        "<" => "bvslt",
        "<=" => "bvsle",
        ">" => "bvsgt",
        ">=" => "bvsge",
        _ => return apply(op, a, b),
    };
    format!("({operator} {a} {b})")
}

fn signed_valid(op: &str, x: &str, y: &str, w: u8) -> String {
    match op {
        "+" | "-" | "*" => {
            let extra = if op == "*" { w } else { 1 };
            let widen = |v: &str| format!("((_ sign_extend {extra}) {v})");
            let wide = apply(op, &widen(x), &widen(y));
            let narrow = widen(&apply(op, x, y));
            format!("(= {wide} {narrow})")
        }
        "/" | "%" => {
            let minimum = bv(numeric::sign(w), w);
            let neg = bv(mask(w), w);
            format!(
                "(and (distinct {y} {}) (or (distinct {x} {minimum}) (distinct {y} {neg})))",
                bv(0, w)
            )
        }
        _ => valid(op, x, y, w),
    }
}
fn extract(x: &str, w: u8, offset: u64, length: u64) -> String {
    format!(
        "(bvand (bvlshr {x} {}) {})",
        bv(offset, w),
        bv(mask(length as u8), w)
    )
}
fn insert(x: &str, v: &str, offset: u8, w: u8) -> String {
    format!("(bvor {x} (bvshl {v} {}))", bv(offset.into(), w))
}

fn membership(d: &Domain<'_>, term: &str) -> String {
    if let Some(spec) = d.value {
        return format!(
            "(and (bvuge {term} {}) (bvule {term} {}))",
            bv(spec.low, d.width),
            bv(spec.high, d.width)
        );
    }
    let codes = d
        .variants
        .values()
        .map(|&v| format!("(= {term} {})", bv(v, d.width)))
        .collect::<Vec<_>>()
        .join(" ");
    format!("(or {codes})")
}

impl<'a, 's> Proof<'a, 's> {
    fn acquire(&mut self, state: &mut State<'s>, name: &'s str, width: u8) -> String {
        let n = self.reads.len() + 1;
        let symbol = self.variable(
            format!("a{n}"),
            plain(width),
            format!("acquire({name})#{n}"),
        );
        let active = format!("live{n}");
        writeln!(
            self.smt,
            "(define-fun {active} () (_ BitVec 32) (ite {} #x00000001 #x00000000))",
            state.on
        )
        .unwrap();
        let cursor = state.cursors.get_mut(name).expect("checked signal");
        let after = self.define(width, format!("(bvadd {} {})", cursor.count, bv(1, width)));
        let before = std::mem::replace(&mut cursor.count, after.clone());
        cursor.last.clone_from(&symbol);
        self.reads.push(Acquisition {
            signal: name,
            symbol: symbol.clone(),
            active,
            before,
            after,
        });
        symbol
    }

    fn history(
        &mut self,
        signal: Token<'s>,
        index: Option<Id>,
        depth: usize,
        order: bool,
    ) -> Result<Symbol> {
        let name = signal.text;
        let &(_, ty) = self
            .params
            .get(name)
            .filter(|(_, ty)| self.bindings.is_empty() && ty.kind == Kind::Signal)
            .ok_or_else(|| {
                signal.error("E70", "expected a signal parameter for acquire history")
            })?;
        let w = ty.width;
        let count = self.cursors[name].count.clone();
        let Some(id) = index else {
            return Ok(Symbol::new(count, plain(w)));
        };
        let pos = self.contract(id, None, depth)?;
        self.select_observation(name, w, count, id, pos, order)
    }

    // Return a possible prefix position and the beginning of the full suffix.
    fn candidates(&mut self, name: &'s str, width: u8, id: Id) -> (Option<usize>, usize) {
        // A free ordinal selects the indexed solver profile but must retain
        // the complete sequence of guarded reads.
        if self.ordinal_name.is_some() && self.reads.len() >= MIN_PREFIX && !self.indexed_history {
            self.smt.push_str("; aid: indexed history\n");
            self.indexed_history = true;
        }
        let (Expr::Literal(index) | Expr::Constant(index, _)) = self.program.exprs[id].kind else {
            return (None, 0);
        };
        if self.reads.len() < MIN_PREFIX {
            return (None, 0);
        }
        let prefix = self
            .prefixes
            .entry(name)
            .or_insert_with(|| fixed_prefix(&self.reads, name, width));
        if prefix.len() < MIN_PREFIX {
            return (None, 0);
        }
        if !self.indexed_history {
            self.smt.push_str("; aid: indexed history\n");
            self.indexed_history = true;
        }
        let at = usize::try_from(index)
            .ok()
            .and_then(|i| prefix.get(i))
            .copied();
        (at, prefix[prefix.len() - 1] + 1)
    }

    fn select_observation(
        &mut self,
        name: &'s str,
        w: u8,
        count: String,
        id: Id,
        pos: Symbol,
        order: bool,
    ) -> Result<Symbol> {
        if pos.ty.domain.is_some() || !matches!(pos.ty.width, 32 | 64) {
            return Err(self.program.exprs[id]
                .at
                .error("E71", "observation index requires an unsigned integer"));
        }
        let width = w.max(pos.ty.width);
        let widen = |v: &str, bits: u8| {
            if width == bits {
                v.to_owned()
            } else {
                format!("((_ zero_extend 32) {v})")
            }
        };
        let i = widen(&pos.raw, pos.ty.width);
        let defined = format!("(and {} (bvult {i} {}))", pos.defined, widen(&count, w));
        let sub = &self.program.exprs[id];
        if sub.at.text == "-"
            && let Expr::Binary(x, y) = sub.kind
            && matches!(self.program.exprs[x].kind, Expr::History(s, None) if s.text == name)
            && matches!(self.program.exprs[y].kind, Expr::Literal(1))
        {
            // The final cursor also keeps the last value on this path. The
            // original definedness and bounds requirements still apply.
            if order {
                let mut last = bv(0, 32);
                for n in 0..self.reads.len() {
                    if self.reads[n].signal == name {
                        let term = format!(
                            "(ite (= {} #x00000001) {} {last})",
                            self.reads[n].active,
                            bv(n as u64 + 1, 32)
                        );
                        last = self.define(32, term);
                    }
                }
                return Ok(Symbol {
                    defined: format!("(and {defined} (distinct {last} #x00000000))"),
                    raw: last,
                    ty: plain(32),
                });
            }
            return Ok(Symbol {
                raw: self.cursors[name].last.clone(),
                ty: plain(w),
                defined,
            });
        }
        let bits = if order { 32 } else { w };
        let key = (name, i.clone(), order);
        let raw = if let Some(selected) = self.selections.get(&key) {
            selected.clone()
        } else {
            // Each executed site's *inclusive* rank is one plus the
            // zero-based index. Inactive sites never supply a value.
            let rank = self.define(width, format!("(bvadd {i} {})", bv(1, width)));
            let mut selected = bv(0, bits);
            let (at, start) = self.candidates(name, w, id);
            for n in (start..self.reads.len()).rev().chain(at) {
                let site = &self.reads[n];
                if site.signal == name {
                    // The independent source walk visits evaluated operands in
                    // order. Only sites whose branch was taken can be selected.
                    let value = if order {
                        bv(n as u64 + 1, bits)
                    } else {
                        site.symbol.clone()
                    };
                    let term = format!(
                        "(ite (and (= {} #x00000001) (= {} {rank})) {} {selected})",
                        site.active,
                        widen(&site.after, w),
                        value
                    );
                    selected = self.define(bits, term);
                }
            }
            self.selections.insert(key, selected.clone());
            selected
        };
        let defined = if order {
            format!("(and {defined} (distinct {raw} #x00000000))")
        } else {
            defined
        };
        Ok(Symbol {
            raw,
            ty: plain(bits),
            defined,
        })
    }

    fn define(&mut self, w: u8, text: String) -> String {
        self.serial += 1;
        let key = format!("v{}", self.serial);
        writeln!(self.smt, "(define-fun {key} () {} {text})", sort(w)).unwrap();
        key
    }

    // Choose a solver encoding, without asserting any equality. The guard
    // in the term itself checks the two subtractions and actual endpoints.
    fn opposite_updates(&self, (name, high, low): (&str, u64, u64)) -> bool {
        if !self.bindings.is_empty() || self.loop_names.is_some() {
            return false;
        }
        let mut found = false;
        for exit in &self.exits {
            let memory = &exit.path.memory;
            let (Some(a), Some(b)) = (memory.get(&(name, high)), memory.get(&(name, low))) else {
                continue;
            };
            let (Some((first, side)), Some((second, other))) = (a.branch, b.branch) else {
                return false;
            };
            if first != second || side == other {
                return false;
            }
            found = true;
        }
        found
    }

    fn integer_term(
        &mut self,
        id: Id,
        left: &Symbol,
        right: &Symbol,
        width: u8,
        mut term: String,
    ) -> String {
        let expr = &self.program.exprs[id];
        let op = expr.at.text;
        let is_signed = signed(left.ty.domain);
        let Expr::Binary(x, y) = expr.kind else {
            unreachable!("expected a binary integer operation")
        };
        // Keep ordinary scalar comparisons intact. A propositional match
        // between a body and its contract should stay cheap for the solver.
        if op == "-" {
            let member = |key: Id| {
                let nodes = &self.program.exprs;
                let (index, old) = match nodes[key].kind {
                    Expr::Old(before) => (before, true),
                    _ => (key, false),
                };
                let Expr::Member(field) = nodes[index].kind else {
                    return None;
                };
                Some((nodes[index].at.text, field, old))
            };
            if let (Some((name, high, old)), Some((other, low, previous))) = (member(x), member(y))
                && name == other
                && high != low
                && old == previous
            {
                self.differences.insert(
                    id,
                    RecordDifference {
                        fields: (name, high, low),
                        old,
                        high: left.raw.clone(),
                        low: right.raw.clone(),
                    },
                );
            }
        } else if matches!(op, "<" | "<=" | ">" | ">=")
            && let Some(lhs) = self.differences.get(&x)
            && let Some(rhs) = self.differences.get(&y)
            && lhs.fields == rhs.fields
            && lhs.old != rhs.old
            && self.opposite_updates(lhs.fields)
        {
            let (a, b, c, d) = (&lhs.high, &lhs.low, &rhs.high, &rhs.low);
            let compare = if is_signed { signed_apply } else { apply };
            let check = if is_signed { signed_valid } else { valid };
            let first = check("-", a, b, left.ty.width);
            let second = check("-", c, d, right.ty.width);
            // A common minuend reverses the order of the subtrahends.
            // Overflow and unrelated endpoints keep the original comparison.
            let reverse = compare(op, d, b);
            let forward = compare(op, a, c);
            term = format!(
                "(ite (and {first} {second}) (ite (= {a} {c}) {reverse} (ite (= {b} {d}) {forward} {term})) {term})"
            );
        }
        if is_signed {
            self.define(width, term)
        } else {
            self.address_expression(width, term)
        }
    }
    fn variable(&mut self, key: String, ty: Type, display: String) -> String {
        if !self.input.contains_key(&key) {
            self.input.insert(key.clone(), display);
            writeln!(self.smt, "(declare-const {key} {})", sort(ty.width)).unwrap();
            if ty.width == 1 {
                self.boolean_names.insert(key.clone());
            } else if signed(ty.domain) {
                self.signed_names.insert(key.clone(), ty.width);
            } else if floating(ty.domain) {
                self.float_names.insert(key.clone(), ty.width);
            } else if let Some(domain) = ty.domain
                && !self.program.domains[domain].address
            {
                writeln!(
                    self.smt,
                    "(assert {})",
                    membership(&self.program.domains[domain], &key)
                )
                .unwrap();
            }
        }
        key
    }
    fn cell(&mut self, name: &'s str, idx: u64) -> String {
        let (p, ty) = self.params[name];
        let field = ty.element(&self.program.records, idx);
        let label = ty.cell_label(&self.program.records, name, idx as usize);
        self.variable(format!("m{p}_{idx}"), field, label)
    }

    fn backing(&self, root: &'s str) -> &'s str {
        self.regions.get(root).map_or(root, |slice| slice.backing)
    }

    fn view_type(&self, name: &'s str) -> Type {
        self.proc
            .slices
            .get(name)
            .map_or_else(|| self.params[name].1, |entry| entry.1)
    }

    fn begin_region(&mut self, part: &Slice<'s>, state: &mut State<'s>) -> Result<()> {
        let (parent, view) = self.proc.slices[part.name.text];
        let w = self.widths[part.offset];
        let start = self.program_value(state, part.offset);
        if let Some(failure) = &part.failure {
            let maximum = self.view_type(parent).count - view.count;
            let success = self.define(1, format!("(bvule {start} {})", bv(maximum.into(), w)));
            self.guard_failure(state, &success, failure)?;
        }
        let region = self.region(parent, part.offset, start, view.count);
        self.regions.insert(part.name.text, region);
        Ok(())
    }

    fn region(
        &mut self,
        parent: &'s str,
        offset: Id,
        mut start: String,
        length: u32,
    ) -> Region<'s> {
        let mut fixed = match self.program.exprs[offset].kind {
            Expr::Literal(k) | Expr::Constant(k, _) => Some(k),
            _ => None,
        };
        if self.widths[offset] == 32 {
            start = format!("((_ zero_extend 32) {start})");
        }
        let backing = self.backing(parent);
        if let Some(outer) = self.regions.get(parent) {
            fixed = outer.fixed.zip(fixed).and_then(|(a, b)| a.checked_add(b));
            start = format!("(bvadd {} {start})", outer.start);
        }
        // A statically impossible success edge can contain a huge literal.
        // Do not form an out-of-range address even while encoding that edge.
        let last = u64::from(self.params[backing].1.count - length);
        fixed = fixed.filter(|&n| n <= last);
        let start = self.define(64, start);
        Region {
            backing,
            start,
            fixed,
        }
    }

    fn positions(
        &mut self,
        root: &'s str,
        index: u64,
        row: Option<&Region<'s>>,
    ) -> Vec<(u64, String)> {
        let slice = row.unwrap_or_else(|| &self.regions[root]);
        let ty = self.view_type(root);
        let stride = ty.cells(&self.program.records) / u64::from(ty.count);
        if let Some(offset) = slice.fixed {
            return vec![(offset * stride + index, "true".into())];
        }
        let length = if row.is_some() { 1 } else { ty.count };
        let last = self.params[slice.backing].1.count - length;
        if row.is_some() && !self.buffers.charge(last as usize + 1) {
            return Vec::new();
        }
        (0..=u64::from(last))
            .map(|k| {
                (
                    k * stride + index,
                    format!("(= {} {})", slice.start, bv(k, 64)),
                )
            })
            .collect()
    }

    fn original_cell(&mut self, state: &State<'s>, root: &'s str, index: u64) -> String {
        state
            .memory
            .get(&(root, index))
            .map(|cell| cell.term.clone())
            .unwrap_or_else(|| self.cell(root, index))
    }

    fn read_cell(&mut self, state: &State<'s>, name: &'s str, index: u64) -> String {
        self.read_at(state, name, index, None)
    }

    fn read_at(
        &mut self,
        state: &State<'s>,
        name: &'s str,
        index: u64,
        row: Option<&Region<'s>>,
    ) -> String {
        let root = self.proc.root(name);
        let base = self.backing(root);
        if self.params[base].1.buffer {
            if let Some(place) = row {
                return self.buffer_load(place.backing, index, Some((place.start.clone(), 64)));
            }
            return self.buffer_load(root, index, None);
        }
        if root == base && row.is_none() {
            return self.original_cell(state, root, index);
        }
        let width = self
            .view_type(root)
            .element(&self.program.records, index)
            .width;
        let mut value = bv(0, width);
        for (i, test) in self.positions(root, index, row).into_iter().rev() {
            let v = self.original_cell(state, base, i);
            value = format!("(ite {test} {v} {value})");
        }
        self.define(width, value)
    }

    fn write_cell(
        &mut self,
        state: &mut State<'s>,
        root: &'s str,
        index: u64,
        value: String,
        row: Option<&Region<'s>>,
    ) {
        let base = self.backing(root);
        if self.params[base].1.buffer {
            if let Some(place) = row {
                self.buffer_store(
                    place.backing,
                    index,
                    value,
                    state.on.clone(),
                    Some((place.start.clone(), 64)),
                );
                return;
            }
            self.buffer_store(root, index, value, state.on.clone(), None);
            return;
        }
        if root == base && row.is_none() {
            state
                .memory
                .insert((root, index), MemoryCell::written(value));
            return;
        }
        let width = self
            .view_type(root)
            .element(&self.program.records, index)
            .width;
        for (i, test) in self.positions(root, index, row) {
            let term = if test == "true" {
                value.clone()
            } else {
                let old = self.original_cell(state, base, i);
                self.define(width, format!("(ite {test} {value} {old})"))
            };
            state.memory.insert((base, i), MemoryCell::written(term));
        }
    }

    // Build the memory summary only after all argument expressions have
    // returned, outside the recursive expression evaluator.
    fn finish_call(
        &mut self,
        state: &mut State<'s>,
        at: Token<'s>,
        f: &Procedure<'s>,
        args: &[Id],
        actual: Vec<Argument<'s>>,
    ) -> String {
        let n = self.pending.len() + 1;
        let mut edits = BTreeMap::new();
        if f.effectful {
            for (i, ((formal, ty), &id)) in f.params.iter().zip(args).enumerate() {
                if !ty.writable() {
                    continue;
                }
                let Expr::Reference(token, true, _) = self.program.exprs[id].kind else {
                    unreachable!("checked edit argument")
                };
                let root = self.proc.root(token.text);
                let (before, row): (&[String], _) = match &actual[i] {
                    Argument::Loan(values, row) => (values, row.as_ref()),
                    Argument::Buffer(..) => (&[], None),
                    _ => unreachable!("missing call entry memory"),
                };
                let writes = f
                    .effects
                    .iter()
                    .any(|e| e.name.text == formal.text && e.at.text == "write");
                if !writes {
                    edits.insert(
                        formal.text,
                        Edited {
                            written: "false".into(),
                            cells: before.to_vec(),
                        },
                    );
                    continue;
                }
                // Only the contract of the callee is available here.
                // The effect bit distinguishes a write-back from no store.
                let written = format!("write{n}_{i}");
                writeln!(self.smt, "(declare-const {written} Bool)").unwrap();
                let backing = self.backing(root);
                self.store_paths
                    .entry(backing)
                    .or_default()
                    .push(format!("(and {} {written})", state.on));
                if ty.buffer {
                    self.buffers
                        .forget(root, format!("(and {} {written})", state.on), None);
                } else if before.is_empty() {
                    let start = row.unwrap_or_else(|| &self.regions[root]).start.clone();
                    let length = if row.is_some() { 1 } else { ty.count };
                    self.buffers.forget(
                        backing,
                        format!("(and {} {written})", state.on),
                        Some((start, length)),
                    );
                }
                let mut cells = Vec::with_capacity(before.len());
                let fields = f.write_fields(formal.text);
                for (j, prior) in before.iter().enumerate() {
                    if fields.is_some_and(|mask| mask & (1u64 << j) == 0) {
                        cells.push(prior.clone());
                        continue;
                    }
                    let cell = ty.element(&self.program.records, j as u64);
                    let label = ty.cell_label(&self.program.records, formal.text, j);
                    let output = self.variable(
                        format!("c{n}_out{i}_{j}"),
                        cell,
                        format!("{}()#{n}.{label}", f.name.text),
                    );
                    let term = self.define(cell.width, format!("(ite {written} {output} {prior})"));
                    self.write_cell(state, root, j as u64, term.clone(), row);
                    cells.push(term);
                }
                edits.insert(formal.text, Edited { written, cells });
            }
        }
        let result = self.variable(
            format!("c{n}"),
            Type::scalar(f.result, f.returns),
            format!("{}()#{n}", f.name.text),
        );
        self.pending.push(Call {
            at,
            path: state.on.clone(),
            actual,
            edits,
            result: result.clone(),
            reads: self.reads.len(),
        });
        result
    }

    fn select_value(&mut self, state: &mut State<'s>, test: Id, left: Id, right: Id) -> String {
        let cond = self.program_value(state, test);
        let (mut yes, mut no) = self.split(state.clone(), &cond);
        let a = self.program_value(&mut yes, left);
        let b = self.program_value(&mut no, right);
        self.merge_cursors(state, &yes, &no, &cond);
        if !self.smt.contains("; aid: scalar joins\n") {
            self.smt.push_str("; aid: scalar joins\n");
        }
        format!("(ite {cond} {a} {b})")
    }

    fn call_value(&mut self, state: &mut State<'s>, at: Token<'s>, args: &[Id]) -> String {
        let f = self
            .program
            .procs
            .iter()
            .find(|p| p.name.text == at.text)
            .expect("checked function");
        let mut actual = Vec::new();
        for (&id, (formal, ty)) in args.iter().zip(&f.params) {
            actual.push(
                if let Expr::Reference(token, _, position) = self.program.exprs[id].kind {
                    let root = self.proc.root(token.text);
                    let row = position.map(|pos| {
                        let term = self.program_value(state, pos);
                        self.region(root, pos, term, 1)
                    });
                    if ty.buffer {
                        Argument::Buffer(root, self.buffers.version(root))
                    } else if !f.contract_reads
                        && f.write_fields(formal.text).is_none()
                        && (row.is_some() || self.regions.contains_key(root))
                        && self.params[self.backing(root)].1.buffer
                    {
                        Argument::Loan(Vec::new(), row)
                    } else if ty.block
                        && self
                            .params
                            .get(self.proc.root(token.text))
                            .is_some_and(|p| !p.1.writable())
                    {
                        Argument::Block(self.proc.root(token.text))
                    } else {
                        let cells = (0..ty.cells(&self.program.records))
                            .map(|i| self.read_at(state, token.text, i, row.as_ref()))
                            .collect();
                        Argument::Loan(cells, row)
                    }
                } else {
                    Argument::Word(self.program_value(state, id))
                },
            );
        }
        self.finish_call(state, at, f, args, actual)
    }

    fn program_value(&mut self, state: &mut State<'s>, id: Id) -> String {
        let x = &self.program.exprs[id];
        let w = self.widths[id];
        let term = match &x.kind {
            Expr::Fits(..) => unreachable!("contract predicate in body"),
            Expr::Convert(inner, dest) => {
                let v = self.program_value(state, *inner);
                crate::casts::terms(
                    &v,
                    self.widths[*inner],
                    self.widths.fp(*inner),
                    self.widths.signed(*inner),
                    *dest,
                )
                .1
            }
            Expr::Reference(..) => unreachable!("reference outside call"),
            Expr::Choice(binding, tree) => {
                if let Some(b) = binding {
                    let value = self.program_value(state, b.subject);
                    state.names.insert(b.name.text, value);
                }
                let result = self.program_value(state, *tree);
                if let Some(b) = binding {
                    state.names.remove(b.name.text);
                }
                return result;
            }
            Expr::Select(test, left, right) => self.select_value(state, *test, *left, *right),
            Expr::Either(left, right) => {
                let a = self.program_value(state, *left);
                let b = self.program_value(state, *right);
                format!("(or {a} {b})")
            }
            Expr::Interval(span) => {
                let raw = self.program_value(state, span.value);
                interval_term(
                    span,
                    &raw,
                    self.widths[span.value],
                    self.widths.signed(span.value),
                )
            }
            Expr::Wrap(inner, _) | Expr::Unbox(inner) => return self.program_value(state, *inner),
            Expr::Is(inner, domain, negative) => {
                let raw = self.program_value(state, *inner);
                let test = membership(&self.program.domains[*domain], &raw);
                if *negative {
                    format!("(not {test})")
                } else {
                    test
                }
            }
            Expr::Call(args) => return self.call_value(state, x.at, args),
            Expr::Name => return state.names[x.at.text].clone(),
            Expr::Floating(inner) => {
                let arg = self.program_value(state, *inner);
                let width = self.widths[*inner];
                if numeric::builtin(x.at.text).is_some() {
                    float::convert(
                        &arg,
                        width,
                        self.widths.fp(*inner),
                        self.widths.signed(*inner),
                        w,
                    )
                } else {
                    self.real_unary(x.at.text, width, &arg)
                }
            }
            Expr::Decimal(digits) => {
                return bv(
                    crate::real::literal(digits, x.at.text == "-", w).expect("checked decimal"),
                    w,
                );
            }
            Expr::Literal(v) if self.widths.fp(id) => {
                return bv(
                    crate::real::integer(*v, x.at.text == "-", w).expect("checked FP literal"),
                    w,
                );
            }
            Expr::Neg(inner) if self.widths.fp(id) => {
                float::unary("-", w, &self.program_value(state, *inner))
            }
            Expr::Neg(inner) => format!("(bvneg {})", self.program_value(state, *inner)),
            Expr::Literal(v) if x.at.text == "-" => return bv(v.wrapping_neg() & mask(w), w),
            Expr::Literal(v) | Expr::Constant(v, _) => return bv(*v, w),
            Expr::Code(inner) => return self.program_value(state, *inner),
            Expr::Old(_) => unreachable!("old outside contract"),
            Expr::Member(k) => return self.read_cell(state, x.at.text, *k),
            Expr::Acquire(name) => return self.acquire(state, name.text, w),
            Expr::RowField(index, field) => {
                let name = x.at.text;
                let ty = self.view_type(self.proc.root(name));
                let count = self.program.records[ty.record.expect("checked block")]
                    .fields
                    .len() as u64;
                if let Expr::Literal(k) | Expr::Constant(k, _) = self.program.exprs[*index].kind {
                    return self.read_cell(state, name, k * count + *field);
                }
                let sub = self.program_value(state, *index);
                let root = self.proc.root(name);
                if self.params[self.backing(root)].1.buffer {
                    return self.buffer_load(root, *field, Some((sub, self.widths[*index])));
                }
                let mut value = bv(0, w);
                for i in 0..u64::from(ty.count) {
                    let item = self.read_cell(state, name, i * count + *field);
                    value = format!(
                        "(ite (= {sub} {}) {item} {value})",
                        bv(i, self.widths[*index])
                    );
                }
                value
            }
            Expr::Index(index) => {
                // The checker already proved the extent and the index type.
                // These two leaves cannot read memory or produce events.
                // Resolve through read_cell to retain edits and loan aliases.
                if let Expr::Literal(k) | Expr::Constant(k, _) = self.program.exprs[*index].kind {
                    return self.read_cell(state, x.at.text, k);
                }
                let sub = self.program_value(state, *index);
                let root = self.proc.root(x.at.text);
                if self.params[self.backing(root)].1.buffer {
                    return self.buffer_load(root, 0, Some((sub, self.widths[*index])));
                }
                let mut value = bv(0, w);
                for i in 0..self.view_type(self.proc.root(x.at.text)).count {
                    let item = self.read_cell(state, x.at.text, i.into());
                    value = format!(
                        "(ite (= {sub} {}) {item} {value})",
                        bv(i.into(), self.widths[*index])
                    );
                }
                value
            }
            Expr::Bits {
                base,
                offset,
                length,
                ..
            } => extract(&self.program_value(state, *base), w, *offset, *length),
            Expr::Pack { values, .. } => {
                let mut raw = bv(0, w);
                for (field, v) in values {
                    raw = insert(&raw, &self.program_value(state, *v), field.offset, w);
                }
                raw
            }
            Expr::Binary(l, r) => {
                let a = self.program_value(state, *l);
                let b = self.program_value(state, *r);
                if self.widths.fp(*l) {
                    if x.at.text == "/" {
                        return self.quotient(w, &a, &b);
                    }
                    if self.points.is_none() && matches!(x.at.text, "==" | "!=") {
                        self.literal_case(&a, &b);
                    }
                    self.real_pair(x.at.text, self.widths[*l], &a, &b)
                } else if self.widths.signed(*l) {
                    signed_apply(x.at.text, &a, &b)
                } else {
                    apply(x.at.text, &a, &b)
                }
            }
            Expr::Not(id) => format!("(not {})", self.program_value(state, *id)),
            Expr::Prefix(_) | Expr::Outcome(_) | Expr::History(..) | Expr::Before(..) => {
                unreachable!("ghost instruction in executable code")
            }
        };
        self.define(w, term)
    }

    fn split_off(&mut self, state: &mut State<'s>, cond: &str) -> State<'s> {
        let mut other = state.clone();
        other.on = self.define(1, format!("(and {} (not {cond}))", state.on));
        state.on = self.define(1, format!("(and {} {cond})", state.on));
        other
    }

    fn split(&mut self, mut state: State<'s>, cond: &str) -> (State<'s>, State<'s>) {
        let other = self.split_off(&mut state, cond);
        (state, other)
    }

    fn guard_failure(&mut self, state: &mut State<'s>, cond: &str, body: &Block<'s>) -> Result<()> {
        let failure = self.split_off(state, cond);
        self.walk(failure, body)?;
        Ok(())
    }

    fn merge_cursors(&mut self, state: &mut State<'s>, a: &State<'s>, b: &State<'s>, cond: &str) {
        for (&name, cursor) in &mut state.cursors {
            let yes = &a.cursors[name];
            let no = &b.cursors[name];
            let width = self.params[name].1.width;
            let mut select = |x: &String, y: &String| {
                if x == y {
                    x.clone()
                } else {
                    self.define(width, format!("(ite {cond} {x} {y})"))
                }
            };
            cursor.count = select(&yes.count, &no.count);
            cursor.last = select(&yes.last, &no.last);
        }
    }

    fn merge(&mut self, state: &mut State<'s>, a: State<'s>, b: State<'s>, cond: &str) {
        self.merge_cursors(state, &a, &b, cond);
        state.on = self.define(1, format!("(or {} {})", a.on, b.on));
        let join = self.serial;
        let cells: std::collections::BTreeSet<_> =
            a.memory.keys().chain(b.memory.keys()).copied().collect();
        for key in cells {
            let x = self.read_cell(&a, key.0, key.1);
            let y = self.read_cell(&b, key.0, key.1);
            let ty = self.params[key.0].1.element(&self.program.records, key.1);
            let v = if x == y {
                x
            } else {
                self.define(ty.width, format!("(ite {cond} {x} {y})"))
            };
            let owner = self.params[key.0].1;
            let branch = if owner.record.is_some() && !owner.block {
                match (a.memory.get(&key), b.memory.get(&key)) {
                    (Some(_), None) => Some((join, true)),
                    (None, Some(_)) => Some((join, false)),
                    (Some(l), Some(r)) if l.term == r.term && l.branch == r.branch => l.branch,
                    _ => None,
                }
            } else {
                None
            };
            state.memory.insert(key, MemoryCell { term: v, branch });
        }
        for (&key, &ty) in &state.mutable {
            let (v, other) = (&a.names[key], &b.names[key]);
            let value = if v == other {
                v.clone()
            } else {
                if !self.smt.contains("; aid: scalar joins\n") {
                    self.smt.push_str("; aid: scalar joins\n");
                }
                self.define(ty.width, format!("(ite {cond} {v} {other})"))
            };
            state.names.insert(key, value);
        }
        for (key, v) in a.staged {
            let other = &b.staged[&key];
            let ty = self.params[key.0].1.element(&self.program.records, key.1);
            let merged = if v == *other {
                v
            } else {
                self.define(ty.width, format!("(ite {cond} {v} {other})"))
            };
            state.staged.insert(key, merged);
        }
    }

    fn retry_states(
        &mut self,
        state: &mut State<'s>,
        attempts: &[Attempt<'s>],
        failure: &Block<'s>,
    ) -> Result<()> {
        let mut current = state.clone();
        let mut stopped = Vec::with_capacity(attempts.len());
        for step in attempts {
            let mut after = self
                .walk(current.clone(), &step.body)?
                .ok_or_else(|| step.test.error("E74", "retry has no path to its test"))?;
            let condition = self.program_value(&mut after, step.condition);
            let (again, stop) = self.split(after, &condition);
            stopped.push(stop);
            current.continue_from(again);
        }
        self.walk(current, failure)?;
        // The false edges are disjoint. Fold them in reverse order
        // without evaluating any condition a second time.
        let mut last = stopped.pop().expect("at least one attempt");
        while let Some(earlier) = stopped.pop() {
            let on = earlier.on.clone();
            let mut merged = state.clone();
            self.merge(&mut merged, earlier, last, &on);
            last = merged;
        }
        state.continue_from(last);
        Ok(())
    }

    fn fallible_terms(
        &mut self,
        state: &mut State<'s>,
        stmt: &Statement<'s>,
    ) -> (u8, String, String) {
        match &stmt.kind {
            Stmt::Fit { dest, source, .. } => {
                let v = self.program_value(state, *source);
                let (guard, result) = crate::casts::terms(
                    &v,
                    self.widths[*source],
                    self.widths.fp(*source),
                    self.widths.signed(*source),
                    *dest,
                );
                (dest.width, guard, result)
            }
            Stmt::Checked { left, right, .. } => {
                let op = match stmt.at.text {
                    "add_checked" | "offset_checked" => "+",
                    "sub_checked" | "distance_checked" => "-",
                    "mul_checked" => "*",
                    "div_checked" => "/",
                    "rem_checked" => "%",
                    _ => unreachable!("checked operation"),
                };
                let a = self.program_value(state, *left);
                let b = self.program_value(state, *right);
                let w = self.widths[*left];
                let signed = self.widths.signed(*left);
                let condition = if signed {
                    signed_valid(op, &a, &b, w)
                } else {
                    valid(op, &a, &b, w)
                };
                let result = if signed {
                    signed_apply(op, &a, &b)
                } else {
                    apply(op, &a, &b)
                };
                (w, condition, result)
            }
            _ => unreachable!("expected a fallible binding"),
        }
    }

    fn shifted_origin(&self, id: Id, index: &str, stable: &BTreeSet<&str>) -> Option<Origin<'s>> {
        let expr = &self.program.exprs[id];
        let Expr::Binary(x, y) = expr.kind else {
            return None;
        };
        if expr.at.text != "+" || self.widths[id] != 32 {
            return None;
        }
        let counter = |k: Id| {
            let item = &self.program.exprs[k];
            matches!(item.kind, Expr::Name) && item.at.text == index
        };
        let offset = &self.program.exprs[if counter(x) {
            y
        } else if counter(y) {
            x
        } else {
            return None;
        }];
        match offset.kind {
            Expr::Literal(n) | Expr::Constant(n, _) => u32::try_from(n).ok().map(Origin::Fixed),
            Expr::Name => {
                let name = offset.at.text;
                if let Some(&(i, ty)) = self.params.get(name) {
                    return (ty.kind == Kind::Int && ty.width == 32 && ty.domain.is_none())
                        .then_some(Origin::Parameter(i));
                }
                stable.contains(name).then_some(Origin::Captured(name))
            }
            _ => None,
        }
    }

    // Effects are statement-level. In particular an exclusive call is not a
    // subexpression, a choice arm, a guard or a checked arithmetic operand.
    fn footprint(
        &self,
        body: &Block<'s>,
        index: &str,
        chunks: bool,
        stable: &BTreeSet<&str>,
    ) -> BTreeMap<&'s str, Footprint<'s>> {
        let mut pending = vec![(body, 0)];
        let mut targets = BTreeSet::new();
        // A child inherits exactly the immutable let bindings preceding it.
        // Pop later definitions before visiting an earlier sibling, even
        // when both siblings use the same local spelling.
        let mut offsets = BTreeMap::new();
        let mut locals = Vec::new();
        while let Some((block, inherited)) = pending.pop() {
            for name in locals.drain(inherited..) {
                offsets.remove(name);
            }
            for stmt in block {
                let depth = locals.len();
                match &stmt.kind {
                    Stmt::Store(place, column, _, kind) => {
                        let origin = if let StoreIndex::BufferRow(id) = kind
                            && let row = &self.program.exprs[*id]
                            && matches!(row.kind, Expr::Name)
                        {
                            if row.at.text == index {
                                Some(Origin::Fixed(0))
                            } else {
                                offsets.get(row.at.text).copied()
                            }
                        } else {
                            None
                        };
                        let name = self.proc.root(place.text);
                        let members = self.params.get(name).and_then(|(_, ty)| {
                            (ty.record.is_some() && !ty.block && !ty.buffer).then(|| 1u64 << column)
                        });
                        targets.insert((name, origin, members));
                    }
                    Stmt::Assign(_, id) | Stmt::Let { value: id, .. } | Stmt::Return(id) => {
                        if let Stmt::Let {
                            mutable: false,
                            name,
                            ..
                        } = &stmt.kind
                            && let Some(base) = self.shifted_origin(*id, index, stable)
                        {
                            locals.push(name.text);
                            offsets.insert(name.text, base);
                        }
                        let expr = &self.program.exprs[*id];
                        if let Expr::Call(args) = &expr.kind {
                            for (i, &arg) in args.iter().enumerate() {
                                if let Expr::Reference(token, true, position) =
                                    self.program.exprs[arg].kind
                                {
                                    let fields = self
                                        .program
                                        .procs
                                        .iter()
                                        .find(|f| f.name.text == expr.at.text)
                                        .and_then(|f| f.write_fields(f.params[i].0.text));
                                    let name = self.proc.root(token.text);
                                    let origin = position.and_then(|id| {
                                        let value = &self.program.exprs[id];
                                        if !matches!(value.kind, Expr::Name)
                                            || self.proc.slices.contains_key(name)
                                        {
                                            None
                                        } else if value.at.text == index {
                                            Some(Origin::Fixed(0))
                                        } else {
                                            offsets.get(value.at.text).copied()
                                        }
                                    });
                                    targets.insert((
                                        name,
                                        origin,
                                        fields.filter(|_| position.is_none()),
                                    ));
                                }
                            }
                        }
                    }
                    Stmt::If(_, left, right) => pending.extend([(left, depth), (right, depth)]),
                    Stmt::Scope {
                        body,
                        discard: false,
                        ..
                    }
                    | Stmt::Walk { body, .. } => pending.push((body, depth)),
                    Stmt::Guard(_, failure)
                    | Stmt::Fit { failure, .. }
                    | Stmt::Checked { failure, .. } => pending.push((failure, depth)),
                    Stmt::Slice(part) => pending.extend(part.failure.iter().map(|b| (b, depth))),
                    Stmt::Retry {
                        attempts, failure, ..
                    } => {
                        pending.push((failure, depth));
                        pending.extend(attempts.iter().map(|a| (&a.body, depth)));
                    }
                    Stmt::Scope { discard: true, .. }
                    | Stmt::Limit(..)
                    | Stmt::Move(..)
                    | Stmt::Drop(_)
                    | Stmt::Stage { .. }
                    | Stmt::Finish { .. } => {}
                }
            }
        }
        let root = |mut key: &'s str| {
            while let Some((parent, _)) = self.proc.slices.get(key) {
                key = parent;
            }
            key
        };
        let mut changes = BTreeMap::new();
        for &(name, origin, members) in &targets {
            let key = root(name);
            let region = match (key == name, origin, members) {
                (true, Some(base), _) => Footprint::Prefix(base, 1),
                (true, None, Some(mask)) => Footprint::Members(mask),
                _ => Footprint::Whole,
            };
            changes.entry(key).or_insert(region).union(region);
        }
        if chunks
            && let Some(Statement {
                kind: Stmt::Slice(part),
                ..
            }) = body.first()
        {
            let key = part.name.text;
            let (base, view) = self.proc.slices[key];
            let start = &self.program.exprs[part.offset];
            // Only the generated iterator slice has this origin. A drop
            // followed by a write through the parent loses the prefix frame.
            if view.writable()
                && self.params.get(base).is_some_and(|(_, ty)| ty.buffer)
                && targets.contains(&(key, None, None))
                && targets.iter().all(|&(x, _, _)| x == key || root(x) != base)
                && start.at.text == "*"
                && let Expr::Binary(k, size) = start.kind
                && matches!(self.program.exprs[k].kind, Expr::Name)
                && self.program.exprs[k].at.text == index
                && matches!(self.program.exprs[size].kind,Expr::Literal(n) if n==u64::from(view.count))
            {
                changes.insert(base, Footprint::Prefix(Origin::Fixed(0), view.count));
            }
        }
        changes
    }

    fn invariant(
        &mut self,
        state: &State<'s>,
        stmt: &Statement<'s>,
        phase: &'static str,
        symbol: &str,
        position: String,
    ) -> Result<String> {
        let Stmt::Walk {
            index,
            contract: Some(plan),
            ..
        } = &stmt.kind
        else {
            unreachable!()
        };
        let mut names = BTreeMap::new();
        for (name, &ty) in &self.widths.heads[&plan.clauses[0]] {
            let value = if name == index.text {
                position.clone()
            } else {
                state.names[name.as_str()].clone()
            };
            names.insert(name.clone(), Symbol::new(value, ty));
        }
        self.loop_names = Some(names);
        self.loop_memory.clone_from(&state.memory);
        let mut accepted = Vec::new();
        for (i, &id) in plan.clauses.iter().enumerate() {
            let at = self.program.exprs[id].at;
            let v = self.contract(id, None, 0)?;
            if v.ty.width != 1 {
                return Err(at.error("E71", "loop invariant must have type bool"));
            }
            if phase == "head" {
                accepted.extend([v.defined, v.raw]);
            } else {
                let check = Symbol {
                    ty: bool_ty(),
                    raw: format!("(=> {} {})", state.on, v.raw),
                    defined: format!("(=> {} {})", state.on, v.defined),
                };
                self.invariants.push(InvariantCheck {
                    member: self.selected_member.take(),
                    clause: id,
                    at,
                    index: *index,
                    phase,
                    symbol: symbol.to_owned(),
                    label: self.input[symbol].clone(),
                    number: i + 1,
                    check,
                });
            }
        }
        self.loop_names = None;
        self.loop_memory.clear();
        Ok(if accepted.is_empty() {
            "true".into()
        } else {
            format!("(and {})", accepted.join(" "))
        })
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
        self.serial += 1;
        let n = self.serial;
        let k = self.variable(
            format!("k{n}"),
            plain(32),
            format!("{}@{}:{}", index.text, stmt.at.line, stmt.at.column),
        );
        let bound = contract.as_ref().and_then(|c| c.bound).map_or_else(
            || bv(u64::from(*count), 32),
            |n| state.names[n.text].clone(),
        );
        let test = if contract.is_some() {
            // A seventeenth counter disables the optional sample.
            if self.proc.fp && self.fp_counters.len() <= 16 {
                self.fp_counters.push((k.clone(), bound.clone()));
            }
            self.invariant(state, stmt, "invariant_base", &k, bv(0, 32))?;
            "bvule"
        } else {
            "bvult"
        };
        writeln!(self.smt, "(assert (=> {} ({test} {k} {bound})))", state.on).unwrap();
        let previous = self.define(
            1,
            format!("(and {} (distinct {k} {}))", state.on, bv(0, 32)),
        );
        let mut inner = state.clone();
        inner.names.insert(index.text, k.clone());
        for (i, (&name, &ty)) in state.mutable.iter().enumerate() {
            let fresh = self.variable(format!("ck{n}_{i}"), ty, name.into());
            let value = self.define(
                ty.width,
                format!("(ite {previous} {fresh} {})", state.names[name]),
            );
            inner.names.insert(name, value);
        }
        // Use the entry values, before introducing the induction counter
        // or havocing mutable locals. Never re-evaluate the initializer.
        let mut stable = BTreeSet::new();
        if let Some(plan) = contract {
            let types = &self.widths.heads[&plan.clauses[0]];
            for &name in state.names.keys() {
                if !state.mutable.contains_key(name) && types.get(name) == Some(&plain(32)) {
                    stable.insert(name);
                }
            }
        }
        let footprint = self.footprint(body, index.text, contract.is_none(), &stable);
        for (i, &(param, ty)) in self.proc.params.iter().enumerate() {
            let name = param.text;
            if *count == 0 || (*count == 1 && contract.is_none()) || !footprint.contains_key(name) {
                continue;
            }
            let flag = format!("prior_{n}_{i}");
            writeln!(self.smt, "(declare-const {flag} Bool)").unwrap();
            let guard = self.define(1, format!("(and {previous} {flag})"));
            self.store_paths
                .entry(name)
                .or_default()
                .push(guard.clone());
            if ty.buffer {
                let span = if let Footprint::Prefix(origin, size) = footprint[name] {
                    Some((
                        origin.term(state),
                        format!(
                            "(bvmul ((_ zero_extend 32) {k}) {})",
                            bv(u64::from(size), 64)
                        ),
                    ))
                } else {
                    None
                };
                self.buffers.forget_span(name, guard, span);
                continue;
            }
            let size = ty.cells(&self.program.records);
            let cost = match footprint[name] {
                Footprint::Members(mask) => mask.count_ones() as usize,
                _ => size as usize,
            };
            if !self.buffers.charge(cost) {
                continue;
            }
            for j in 0..size {
                if let Footprint::Members(mask) = footprint[name]
                    && mask & (1u64 << j) == 0
                {
                    continue;
                }
                let field = ty.element(&self.program.records, j);
                let before = self.read_cell(state, name, j);
                let fresh = self.variable(
                    format!("ck{n}_{i}_{j}"),
                    field,
                    ty.cell_label(&self.program.records, name, j as usize),
                );
                let value = self.define(field.width, format!("(ite {guard} {fresh} {before})"));
                inner.memory.insert((name, j), MemoryCell::written(value));
            }
        }
        if contract.is_some() {
            let predicate = self.invariant(&inner, stmt, "head", &k, k.clone())?;
            let accepted = self.define(1, predicate);
            self.steps
                .push(format!("(and {} (not {accepted}))", inner.on));
            inner.on = self.define(1, format!("(and {} {accepted})", inner.on));
            let (active, exit) = self.split(inner, &format!("(bvult {k} {bound})"));
            let end = self
                .walk(active, body)?
                .ok_or_else(|| stmt.at.error("E74", "missing induction latch"))?;
            self.invariant(
                &end,
                stmt,
                "invariant_step",
                &k,
                format!("(bvadd {k} {})", bv(1, 32)),
            )?;
            self.steps.push(end.on);
            state.continue_from(exit);
            return Ok(());
        }
        let mut end = self.walk(inner, body)?.expect("checked latch");
        let last = self.define(1, format!("(= (bvadd {k} {}) {bound})", bv(1, 32)));
        self.steps.push(format!("(and {} (not {last}))", end.on));
        end.on = self.define(1, format!("(and {} {last})", end.on));
        state.continue_from(end);
        Ok(())
    }

    fn conditional(
        &mut self,
        state: &mut State<'s>,
        test: Id,
        yes: &Block<'s>,
        no: &Block<'s>,
    ) -> Result<bool> {
        let cond = self.program_value(state, test);
        let (left, right) = self.split(state.clone(), &cond);
        let a = self.walk(left, yes)?;
        let b = self.walk(right, no)?;
        match (a, b) {
            (None, None) => return Ok(false),
            (Some(arm), None) | (None, Some(arm)) => state.continue_from(arm),
            (Some(a), Some(b)) => self.merge(state, a, b, &cond),
        }
        Ok(true)
    }

    fn fallible_arm(&mut self, state: &mut State<'s>, stmt: &Statement<'s>) -> Result<()> {
        let (Stmt::Fit { name, failure, .. } | Stmt::Checked { name, failure, .. }) = &stmt.kind
        else {
            unreachable!()
        };
        let (width, guard, result) = self.fallible_terms(state, stmt);
        let condition = self.define(1, guard);
        self.guard_failure(state, &condition, failure)?;
        state.names.insert(name.text, self.define(width, result));
        Ok(())
    }

    fn store(
        &mut self,
        state: &mut State<'s>,
        name: Token<'s>,
        index: u64,
        value: Id,
        address: &StoreIndex<'s>,
    ) {
        let v = self.program_value(state, value);
        let root = self.proc.root(name.text);
        let backing = self.backing(root);
        let paths = self.store_paths.entry(backing).or_default();
        if paths.last() != Some(&state.on) {
            paths.push(state.on.clone());
        }
        if let StoreIndex::BufferRow(id) = address {
            let row = self.program_value(state, *id);
            self.buffer_store(
                root,
                index,
                v,
                state.on.clone(),
                Some((row, self.widths[*id])),
            );
        } else {
            self.write_cell(state, root, index, v, None);
        }
    }

    fn record_exit(&mut self, mut state: State<'s>, stmt: &Statement<'s>, id: Id) {
        let result = self.program_value(&mut state, id);
        let actions = match &stmt.kind {
            Stmt::Finish { actions, .. } => actions
                .iter()
                .map(|(op, r)| (op.text, self.proc.root(r.text)))
                .collect(),
            _ => vec![],
        };
        self.exits.push(Exit {
            at: stmt.at,
            path: state,
            result,
            literal_status: self.literal_status(id),
            actions,
        });
    }

    // Blocks and expressions have separate depth budgets. Keep transient
    // branch states and terminal data out of each recursive dispatch frame.
    fn walk(&mut self, mut state: State<'s>, body: &Block<'s>) -> Result<Option<State<'s>>> {
        for stmt in body {
            match &stmt.kind {
                Stmt::Move(..) | Stmt::Drop(..) => {}
                Stmt::Slice(part) => self.begin_region(part, &mut state)?,
                Stmt::Store(name, index, value, address) => {
                    self.store(&mut state, *name, *index, *value, address)
                }
                Stmt::Limit(..) => {}
                Stmt::Walk { .. } => self.traversal(&mut state, stmt)?,
                Stmt::Scope { body, discard, .. } => {
                    if !discard {
                        let Some(end) = self.walk(state.clone(), body)? else {
                            return Ok(None);
                        };
                        state.continue_from(end);
                    }
                }
                Stmt::Assign(name, value) => {
                    let v = self.program_value(&mut state, *value);
                    state.names.insert(name.text, v);
                }
                Stmt::Let {
                    name,
                    value,
                    mutable,
                    ..
                } => {
                    if *mutable {
                        state
                            .mutable
                            .insert(name.text, self.widths.mutable_type(*value));
                    }
                    let v = self.program_value(&mut state, *value);
                    state.names.insert(name.text, v);
                }
                Stmt::Stage { slot, index, value } => {
                    let v = self.program_value(&mut state, *value);
                    state.staged.insert((self.proc.root(slot.text), *index), v);
                }
                Stmt::Fit { .. } | Stmt::Checked { .. } => self.fallible_arm(&mut state, stmt)?,
                Stmt::Retry {
                    attempts, failure, ..
                } => self.retry_states(&mut state, attempts, failure)?,
                Stmt::Guard(test, failure) => {
                    let cond = self.program_value(&mut state, *test);
                    self.guard_failure(&mut state, &cond, failure)?;
                }
                Stmt::If(test, yes, no) => {
                    if !self.conditional(&mut state, *test, yes, no)? {
                        return Ok(None);
                    }
                }
                Stmt::Return(id) | Stmt::Finish { result: id, .. } => {
                    self.record_exit(state, stmt, *id);
                    return Ok(None);
                }
            }
        }
        Ok(Some(state))
    }

    fn literal_status(&self, id: Id) -> Option<u64> {
        if !self.proc.fp || floating(self.proc.returns) {
            return None;
        }
        let expr = &self.program.exprs[id];
        let word = match expr.kind {
            Expr::Constant(v, _) => v,
            Expr::Literal(v) if expr.at.text == "-" => v.wrapping_neg(),
            Expr::Literal(v) => v,
            _ => return None,
        };
        Some(word & mask(self.proc.result))
    }

    fn return_filter(&self, id: Id, truth: bool) -> Option<(u64, bool)> {
        if !self.proc.fp || !self.bindings.is_empty() {
            return None;
        }
        let condition = &self.program.exprs[id];
        let Expr::Binary(x, y) = condition.kind else {
            return None;
        };
        let equals = match condition.at.text {
            "==" => truth,
            "!=" => !truth,
            _ => return None,
        };
        for (result, key) in [(x, y), (y, x)] {
            let expr = &self.program.exprs[result];
            if matches!(expr.kind, Expr::Name) && expr.at.text == "result" {
                return Some((self.literal_status(key)?, equals));
            }
        }
        None
    }

    fn projected_cell(&mut self, name: &'s str, idx: u64, field: Type) -> Option<Symbol> {
        let mut cases = Vec::new();
        for i in 0..self.exits.len() {
            // Keep the full set of inputs for a source-level counterexample.
            let word = self.exits[i]
                .path
                .memory
                .get(&(name, idx))
                .map(|cell| cell.term.clone())
                .unwrap_or_else(|| self.cell(name, idx));
            let status = self.exits[i].literal_status;
            if status.is_none_or(|code| {
                self.status_filters
                    .iter()
                    .all(|&(key, eq)| (key == code) == eq)
            }) {
                cases.push((i, word));
            }
        }
        let first = &cases.first()?.1;
        if cases.iter().all(|(_, v)| v == first) {
            return Some(Symbol::new(first.clone(), field));
        }
        let mut raw = bv(0, field.width);
        for (i, v) in cases.into_iter().rev() {
            raw = format!("(ite {} {v} {raw})", self.exits[i].path.on);
        }
        Some(Symbol::new(self.define(field.width, raw), field))
    }

    fn no_stores(&mut self, operand: Token<'s>) -> Result<Symbol> {
        let name = operand.text;
        if let Some(edit) = self.edits.get(name) {
            return Ok(Symbol::new(format!("(not {})", edit.written), bool_ty()));
        }
        if !self.bindings.is_empty() || !self.params.get(name).is_some_and(|(_, ty)| ty.writable())
        {
            return Err(operand.error("E70", "unwritten requires an edit or own memory parameter"));
        }
        if self.loop_names.is_none()
            && let Some(flag) = self.unwritten.get(name)
        {
            return Ok(Symbol::new(flag.clone(), bool_ty()));
        }
        let predicate = match self.store_paths.get(name) {
            Some(paths) => format!("(not (or {}))", paths.join(" ")),
            None => "true".into(),
        };
        let flag = self.define(1, predicate);
        if self.loop_names.is_none() {
            self.unwritten.insert(name, flag.clone());
        }
        Ok(Symbol::new(flag, bool_ty()))
    }

    fn outcome(&mut self, op: &str, name: &str) -> String {
        let mut paths = Vec::new();
        for exit in &self.exits {
            if exit.actions.contains(&(op, name)) {
                paths.push(exit.path.on.as_str());
            }
        }
        let expr = if paths.is_empty() {
            "false".to_string()
        } else {
            format!("(or {})", paths.join(" "))
        };
        self.define(1, expr)
    }

    fn access(&mut self, at: Token<'s>, idx: u64, old: bool) -> Result<Symbol> {
        let name = at.text;
        if let Some(loan) = self.block_loans.get(name).copied() {
            // Blocks cannot be edited or moved. The input word remains the
            // same at every call and is needed only for a referenced field.
            if idx >= loan.ty.cells(&self.program.records) {
                return Err(at.error("E24", "invalid loan index"));
            }
            let term = self.cell(loan.root, idx);
            let field = loan.ty.element(&self.program.records, idx);
            if let Some((call, parameter)) = loan.diagnostic {
                let key = format!("arg{}_{parameter}_{idx}", call + 1);
                if !self.arguments.contains_key(&key) {
                    let label = loan
                        .ty
                        .cell_label(&self.program.records, name, idx as usize);
                    writeln!(
                        self.smt,
                        "(define-fun {key} () {} {term})",
                        sort(field.width)
                    )
                    .unwrap();
                    if signed(field.domain) {
                        self.signed_names.insert(key.clone(), field.width);
                    } else if floating(field.domain) {
                        self.float_names.insert(key.clone(), field.width);
                    }
                    self.arguments.insert(key, (call, label));
                }
            }
            return Ok(Symbol::new(term, field));
        }
        if let Some((ty, fields)) = self.loans.get(name) {
            let fields = if old {
                fields
            } else {
                self.edits.get(name).map_or(fields, |edit| &edit.cells)
            };
            let raw = fields
                .get(idx as usize)
                .ok_or_else(|| at.error("E24", "invalid loan index"))?;
            return Ok(Symbol::new(
                raw.clone(),
                ty.element(&self.program.records, idx),
            ));
        }
        let &(_, ty) = self
            .params
            .get(name)
            .ok_or_else(|| at.error("E70", "unknown row"))?;
        if old && ty.kind != Kind::View {
            return Err(at.error("E70", "old requires an object"));
        }
        if !matches!(ty.kind, Kind::View | Kind::Receipt | Kind::Slot) {
            return Err(at.error("E70", "expected an input or output row"));
        }
        if idx >= ty.cells(&self.program.records) {
            return Err(at.error("E24", "postcondition index outside row"));
        }
        let field = ty.element(&self.program.records, idx);
        if ty.kind == Kind::Slot {
            let mut raw = bv(0, field.width);
            for exit in self.exits.iter().rev() {
                if exit.actions.contains(&("publish", name)) {
                    raw = format!(
                        "(ite {} {} {raw})",
                        exit.path.on,
                        exit.path.staged[&(name, idx)]
                    );
                }
            }
            return Ok(Symbol {
                raw: self.define(field.width, raw),
                ty: field,
                defined: self.outcome("publish", name),
            });
        }
        if !self
            .proc
            .effects
            .iter()
            .any(|e| e.at.text == "read" && e.name.text == name)
        {
            return Err(at.error("E21", "missing read effect in postcondition"));
        }
        if self.loop_names.is_some() && !old {
            let value = self
                .loop_memory
                .get(&(name, idx))
                .map(|cell| cell.term.clone())
                .unwrap_or_else(|| self.cell(name, idx));
            return Ok(Symbol::new(value, field));
        }
        if ty.writable() && !old && !self.exits.is_empty() {
            if !self.status_filters.is_empty()
                && let Some(symbol) = self.projected_cell(name, idx, field)
            {
                return Ok(symbol);
            }
            let mut raw = bv(0, field.width);
            for i in (0..self.exits.len()).rev() {
                let v = self.exits[i]
                    .path
                    .memory
                    .get(&(name, idx))
                    .map(|cell| cell.term.clone())
                    .unwrap_or_else(|| self.cell(name, idx));
                raw = format!("(ite {} {v} {raw})", self.exits[i].path.on);
            }
            return Ok(Symbol::new(self.define(field.width, raw), field));
        }
        Ok(Symbol::new(self.cell(name, idx), field))
    }

    fn block_word(&self, base: Token<'s>, index: Id, field: u64) -> Result<u64> {
        let ty = self
            .block_loans
            .get(base.text)
            .map(|p| p.ty)
            .or_else(|| self.loans.get(base.text).map(|p| p.0))
            .or_else(|| self.params.get(base.text).map(|p| p.1))
            .ok_or_else(|| base.error("E70", "unknown record block"))?;
        let sub = &self.program.exprs[index];
        let row = match sub.kind {
            Expr::Literal(k) if sub.at.text == "-" && k != 0 => {
                return Err(base.error("E24", "negative record index"));
            }
            Expr::Literal(k) => k,
            Expr::Constant(k, t) if t.unsigned() => k,
            _ => return Err(sub.at.error("E70", "expected a constant record index")),
        };
        if row >= u64::from(ty.count) {
            return Err(base.error("E24", "contract index outside block"));
        }
        let n = self.program.records[ty.record.expect("checked record block")]
            .fields
            .len() as u64;
        Ok(row * n + field)
    }

    fn contract_leaf(&mut self, id: Id, expected: Option<Type>, next: usize) -> Result<Symbol> {
        let expr = &self.program.exprs[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Call(_) | Expr::Choice(..) | Expr::Select(..) | Expr::Either(..) => {
                return Err(at.error("E70", "executable operation in contract"));
            }
            Expr::Name if self.ordinal_name == Some(at.text) => {
                Symbol::new("ordinal".into(), plain(32))
            }
            Expr::Name if self.loop_names.is_some() => self
                .loop_names
                .as_ref()
                .and_then(|names| names.get(at.text))
                .filter(|_| at.text != "result")
                .ok_or_else(|| at.error("E70", "expected a live scalar in loop invariant"))?
                .clone(),
            Expr::Name if !self.bindings.is_empty() => self
                .bindings
                .get(at.text)
                .ok_or_else(|| at.error("E70", "unbound contract name"))?
                .clone(),
            Expr::Name if at.text == "result" => Symbol::new(
                "ret".into(),
                Type::scalar(self.proc.result, self.proc.returns),
            ),
            Expr::Name => {
                let &(p, ty) = self
                    .params
                    .get(at.text)
                    .filter(|(_, ty)| ty.kind == Kind::Int)
                    .ok_or_else(|| at.error("E70", "expected a scalar parameter or result"))?;
                Symbol::new(format!("p{p}"), ty)
            }
            Expr::Decimal(digits) => {
                let ty = expected
                    .filter(|t| floating(t.domain))
                    .unwrap_or(Type::scalar(64, Some(numeric::F64)));
                let bits = crate::real::literal(digits, at.text == "-", ty.width)
                    .ok_or_else(|| at.error("E71", "floating literal outside range"))?;
                Symbol::new(bv(bits, ty.width), ty)
            }
            Expr::Literal(k) => {
                let w = expected.map_or(64, |t| t.width);
                let domain = expected.and_then(|t| t.domain);
                if floating(domain) {
                    let bits = crate::real::integer(*k, at.text == "-", w)
                        .ok_or_else(|| at.error("E71", "inexact integer in floating expression"))?;
                    return Ok(Symbol::new(bv(bits, w), Type::scalar(w, domain)));
                }
                if signed(domain) || (expected.is_none() && at.text == "-") {
                    let bits = numeric::literal(at, *k, w)
                        .ok_or_else(|| at.error("E71", "signed literal out of range"))?;
                    return Ok(Symbol::new(
                        bv(bits, w),
                        Type::scalar(w, domain.or(Some(numeric::I64))),
                    ));
                }
                if w == 1 || at.text == "-" || *k > mask(w) {
                    return Err(at.error("E71", "postcondition literal out of range"));
                }
                Symbol::new(bv(*k, w), plain(w))
            }
            Expr::Constant(v, ty) => Symbol::new(bv(*v, ty.width), *ty),
            Expr::Acquire(_) => {
                return Err(at.error("E70", "acquire is unavailable in postconditions"));
            }
            Expr::Outcome(operand) if at.text == "unwritten" => self.no_stores(*operand)?,
            Expr::Outcome(operand) => {
                let (op, kind) = match at.text {
                    "published" => ("publish", Kind::Slot),
                    "cancelled" => ("cancel", Kind::Slot),
                    "consumed" => ("consume", Kind::Receipt),
                    "retained" => ("retain", Kind::Receipt),
                    _ => unreachable!(),
                };
                if !self
                    .params
                    .get(operand.text)
                    .is_some_and(|(_, ty)| ty.kind == kind)
                {
                    return Err(operand.error("E70", "outcome applied to the wrong resource"));
                }
                Symbol::new(self.outcome(op, operand.text), bool_ty())
            }
            Expr::Old(id) => {
                let inner = &self.program.exprs[*id];
                let idx = match inner.kind {
                    Expr::RowField(index, field) if self.buffer_binding(inner.at.text) => {
                        return self.buffer_contract(inner.at, index, field, true, next);
                    }
                    Expr::Index(index) if self.buffer_binding(inner.at.text) => {
                        return self.buffer_contract(inner.at, index, 0, true, next);
                    }
                    Expr::Member(idx) => idx,
                    Expr::RowField(index, field) => self.block_word(inner.at, index, field)?,
                    Expr::Index(i) => {
                        let sub = &self.program.exprs[i];
                        match sub.kind {
                            Expr::Literal(k) if sub.at.text == "-" && k != 0 => {
                                return Err(inner.at.error("E24", "negative index"));
                            }
                            Expr::Literal(k) => k,
                            Expr::Constant(k, ty) if ty.unsigned() => k,
                            _ => {
                                return Err(sub
                                    .at
                                    .error("E70", "expected a constant record index"));
                            }
                        }
                    }
                    _ => return Err(at.error("E70", "old requires a memory cell")),
                };
                self.access(inner.at, idx, true)?
            }
            Expr::Member(idx) => self.access(at, *idx, false)?,
            Expr::RowField(index, field) if self.buffer_binding(at.text) => {
                self.buffer_contract(at, *index, *field, false, next)?
            }
            Expr::Index(index) if self.buffer_binding(at.text) => {
                self.buffer_contract(at, *index, 0, false, next)?
            }
            Expr::RowField(index, field) => {
                let flat = self.block_word(at, *index, *field)?;
                self.access(at, flat, false)?
            }
            Expr::Index(index) => {
                let sub = &self.program.exprs[*index];
                let idx = match sub.kind {
                    Expr::Literal(k) if sub.at.text == "-" && k != 0 => {
                        return Err(at.error("E24", "negative index"));
                    }
                    Expr::Literal(k) => k,
                    Expr::Constant(k, ty) if ty.unsigned() => k,
                    _ => return Err(sub.at.error("E70", "expected a constant record index")),
                };
                self.access(at, idx, false)?
            }

            _ => unreachable!("not a contract leaf"),
        })
    }

    fn result_product(&self, a: &str, b: &str, width: u8) -> Option<(String, String)> {
        if !self.bindings.is_empty() || (a != "ret" && b != "ret") {
            return None;
        }
        let zero = bv(0, width);
        let mut word = None;
        let mut has_zero = false;
        for exit in &self.exits {
            let term = exit.result.as_str();
            if term == zero {
                has_zero = true;
            } else if term.starts_with('(') || word.is_some_and(|s| s != term) {
                return None;
            } else {
                word = Some(term);
            }
        }
        let factor = word.filter(|_| has_zero)?;
        let x = if a == "ret" { factor } else { a };
        let y = if b == "ret" { factor } else { b };
        let product = apply("*", x, y);
        let checked = valid("*", x, y, width);
        // The nonzero arm proves its own identity and full overflow test.
        // The caller still checks definedness of both source operands.
        Some((
            format!("(ite (= ret {zero}) {zero} {product})"),
            format!("(or (= ret {zero}) (and (= ret {factor}) {checked}))"),
        ))
    }

    fn contract_binary(&mut self, id: Id, expected: Option<Type>, next: usize) -> Result<Symbol> {
        let expr = &self.program.exprs[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Binary(x, y) if matches!(at.text, "&&" | "||" | "=>") => {
                let a = self.contract(*x, Some(bool_ty()), next)?;
                let filter = self.return_filter(*x, at.text != "||");
                if let Some(status) = filter {
                    self.status_filters.push(status);
                }
                let rhs = self.contract(*y, Some(bool_ty()), next);
                if filter.is_some() {
                    self.status_filters.pop();
                }
                let b = rhs?;
                let (op, when) = match at.text {
                    "&&" => ("and", a.raw.clone()),
                    "||" => ("or", format!("(not {})", a.raw)),
                    _ => ("=>", a.raw.clone()),
                };
                let formula = format!("({op} {} {})", a.raw, b.raw);
                if let Some(selected) = self.selected_member.take() {
                    self.selected_member = Some(format!("(and {} {when} {selected})", a.defined));
                }
                Symbol {
                    raw: self.define(1, formula),
                    ty: bool_ty(),
                    defined: format!("(and {} (=> {when} {}))", a.defined, b.defined),
                }
            }
            Expr::Binary(x, y) => {
                let comparison = matches!(
                    at.text,
                    "==" | "!=" | "<" | ">" | "<=" | ">=" | "equal_or_both_nan"
                );
                let mut context = if comparison { None } else { expected };
                if context.is_none()
                    && [*x, *y].iter().all(|&i| {
                        matches!(
                            self.program.exprs[i].kind,
                            Expr::Literal(_) | Expr::Decimal(_)
                        )
                    })
                    && [*x, *y]
                        .iter()
                        .any(|&i| matches!(self.program.exprs[i].kind, Expr::Decimal(_)))
                {
                    context = Some(Type::scalar(64, Some(numeric::F64)));
                }
                if context.is_none()
                    && [*x, *y]
                        .iter()
                        .all(|&i| matches!(self.program.exprs[i].kind, Expr::Literal(_)))
                    && [*x, *y]
                        .iter()
                        .any(|&i| self.program.exprs[i].at.text == "-")
                {
                    context = Some(Type::scalar(64, Some(numeric::I64)));
                }
                let (a, b) = if context.is_none()
                    && matches!(
                        self.program.exprs[*x].kind,
                        Expr::Literal(_) | Expr::Decimal(_)
                    ) {
                    let b = self.contract(*y, None, next)?;
                    (self.contract(*x, Some(b.ty), next)?, b)
                } else {
                    let a = self.contract(*x, context, next)?;
                    let b = self.contract(*y, Some(a.ty), next)?;
                    (a, b)
                };
                if at.text == "equal_or_both_nan" {
                    if !floating(a.ty.domain) {
                        return Err(at.error(
                            "E71",
                            "equal_or_both_nan requires floating operands of the same type",
                        ));
                    }
                    let term =
                        if let Some(pair) = float::zero_alternatives(a.ty.width, &a.raw, &b.raw) {
                            let term = format!("(or {} {})", pair[0], pair[1]);
                            self.zero_cases.get_or_insert(pair);
                            term
                        } else {
                            float::equal_or_both_nan(a.ty.width, &a.raw, &b.raw)
                        };
                    return Ok(Symbol {
                        raw: self.define(1, term),
                        ty: bool_ty(),
                        defined: format!("(and {} {})", a.defined, b.defined),
                    });
                }
                if floating(a.ty.domain) {
                    if !comparison && !matches!(at.text, "+" | "-" | "*" | "/") {
                        return Err(at.error("E71", "not a floating operation"));
                    }
                    let ty = if comparison { bool_ty() } else { a.ty };
                    return Ok(Symbol {
                        raw: self.fp_contract_pair(at.text, &a, &b, ty.width),
                        ty,
                        defined: format!("(and {} {})", a.defined, b.defined),
                    });
                }
                if signed(a.ty.domain) {
                    let ty = if comparison {
                        bool_ty()
                    } else {
                        Type::scalar(a.ty.width, a.ty.domain)
                    };
                    let term = signed_apply(at.text, &a.raw, &b.raw);
                    let guard = signed_valid(at.text, &a.raw, &b.raw, a.ty.width);
                    return Ok(Symbol {
                        raw: self.integer_term(id, &a, &b, ty.width, term),
                        ty,
                        defined: format!("(and {} {} {guard})", a.defined, b.defined),
                    });
                }
                if (a.ty.width == 1 || a.ty.domain.is_some()) && !matches!(at.text, "==" | "!=") {
                    return Err(at.error("E71", "expected integer operands or nominal equality"));
                }
                // Record the shape of the obligation, not a solver outcome.
                // In particular, keep the full double-width overflow check.
                let product = at.text == "*"
                    && [*x, *y].into_iter().all(|i| {
                        !matches!(
                            self.program.exprs[i].kind,
                            Expr::Literal(_) | Expr::Constant(..)
                        )
                    });
                if product && !self.symbolic_product {
                    self.smt.push_str("; aid: symbolic product\n");
                    self.symbolic_product = true;
                }
                let width = if comparison { 1 } else { a.ty.width };
                let projection = if product {
                    self.result_product(&a.raw, &b.raw, width)
                } else {
                    None
                };
                let (formula, safe) = projection.unwrap_or_else(|| {
                    (
                        apply(at.text, &a.raw, &b.raw),
                        valid(at.text, &a.raw, &b.raw, a.ty.width),
                    )
                });
                Symbol {
                    raw: self.integer_term(id, &a, &b, width, formula),
                    ty: plain(width),
                    defined: format!("(and {} {} {safe})", a.defined, b.defined),
                }
            }

            _ => unreachable!("expected a binary expression"),
        })
    }

    // Keep the frame of the common recursive dispatcher small, even for
    // mixed contracts near the structural depth limit in a debug build.
    fn contract_unary(&mut self, id: Id, expected: Option<Type>, next: usize) -> Result<Symbol> {
        let expr = &self.program.exprs[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Fits(inner, dest) | Expr::Convert(inner, dest) => {
                let x = self.contract(*inner, None, next)?;
                let d = x.ty.domain;
                if !crate::casts::valid_source(x.ty.width, d) {
                    return Err(at.error("E71", "numeric source required"));
                }
                let (guard, value) =
                    crate::casts::terms(&x.raw, x.ty.width, floating(d), signed(d), *dest);
                if matches!(expr.kind, Expr::Fits(..)) {
                    Symbol {
                        ty: bool_ty(),
                        raw: self.define(1, guard),
                        defined: x.defined,
                    }
                } else {
                    Symbol {
                        ty: *dest,
                        raw: self.define(dest.width, value),
                        defined: format!("(and {} {guard})", x.defined),
                    }
                }
            }
            Expr::Neg(inner) => {
                let x = self.contract(*inner, expected, next)?;
                if floating(x.ty.domain) {
                    let raw = self.define(x.ty.width, float::unary("-", x.ty.width, &x.raw));
                    Symbol { raw, ..x }
                } else {
                    if !signed(x.ty.domain) {
                        return Err(at.error("E71", "unary minus requires a signed operand"));
                    }
                    let w = x.ty.width;
                    let minimum = bv(numeric::sign(w), w);
                    Symbol {
                        raw: self.define(w, format!("(bvneg {})", x.raw)),
                        defined: format!("(and {} (distinct {} {minimum}))", x.defined, x.raw),
                        ty: x.ty,
                    }
                }
            }
            Expr::Reference(..) => return Err(at.error("E70", "cannot borrow from a contract")),
            Expr::Is(inner, domain, negative) => {
                let d = &self.program.domains[*domain];
                let x = self.contract(*inner, Some(plain(d.width)), next)?;
                let test = membership(d, &x.raw);
                Symbol {
                    raw: if *negative {
                        format!("(not {test})")
                    } else {
                        test
                    },
                    ty: bool_ty(),
                    defined: x.defined,
                }
            }
            Expr::Wrap(inner, domain) => {
                let d = &self.program.domains[*domain];
                let x = self.contract(*inner, Some(plain(d.width)), next)?;
                let defined = format!("(and {} {})", x.defined, membership(d, &x.raw));
                Symbol {
                    raw: x.raw,
                    ty: Type::scalar(d.width, Some(*domain)),
                    defined,
                }
            }
            Expr::Unbox(inner) => {
                let mut x = self.contract(*inner, None, next)?;
                if x.ty
                    .domain
                    .take()
                    .and_then(|id| self.program.domains[id].value)
                    .is_none_or(|d| d.member != at.text)
                {
                    return Err(at.error("E91", "unknown underlying value"));
                }
                x
            }
            Expr::Code(inner) => {
                let mut x = self.contract(*inner, None, next)?;
                if signed(x.ty.domain) || floating(x.ty.domain) {
                    return Err(at.error("E71", "numeric values are not nominal codes"));
                }
                if x.ty
                    .domain
                    .is_some_and(|id| self.program.domains[id].value.is_some())
                {
                    return Err(at.error("E91", "use the underlying value member"));
                }
                if x.ty
                    .domain
                    .is_some_and(|id| self.program.domains[id].address)
                    != (at.text == "raw")
                {
                    return Err(at.error(
                        "E58",
                        "raw() is for addresses, code() is for enums and errors",
                    ));
                }
                if x.ty.domain.take().is_none() {
                    return Err(at.error("E71", "expected nominal value"));
                }
                x
            }
            Expr::Not(id) => {
                let a = self.contract(*id, Some(bool_ty()), next)?;
                Symbol {
                    raw: format!("(not {})", a.raw),
                    ..a
                }
            }
            _ => unreachable!("not a unary expression"),
        })
    }

    fn contract_fields(&mut self, id: Id, expected: Option<Type>, next: usize) -> Result<Symbol> {
        let expr = &self.program.exprs[id];
        let at = expr.at;
        Ok(match &expr.kind {
            Expr::Bits {
                base,
                offset,
                length,
                width,
            } => {
                let a = self.contract(*base, width.map(plain).or(expected), next)?;
                let w = a.ty.width;
                if w == 1
                    || a.ty.domain.is_some()
                    || *length == 0
                    || *offset >= u64::from(w)
                    || *length > u64::from(w) - offset
                {
                    return Err(at.error("E71", "invalid postcondition bit range"));
                }
                Symbol {
                    raw: extract(&a.raw, w, *offset, *length),
                    ..a
                }
            }
            Expr::Pack { width, values } => {
                let mut ret = Symbol::new(bv(0, *width), plain(*width));
                for (field, arg) in values {
                    let a = self.contract(*arg, Some(plain(*width)), next)?;
                    ret.raw = insert(&ret.raw, &a.raw, field.offset, *width);
                    ret.defined = format!(
                        "(and {} {} (bvule {} {}))",
                        ret.defined,
                        a.defined,
                        a.raw,
                        bv(mask(field.length), *width)
                    );
                }
                ret
            }
            _ => unreachable!("not a bit field"),
        })
    }

    fn prefix_conclusion(&self, mut id: Id) -> Option<Id> {
        loop {
            let expr = &self.program.exprs[id];
            match expr.kind {
                Expr::Binary(_, right) if expr.at.text == "=>" => id = right,
                Expr::Prefix(_) => return Some(id),
                _ => return None,
            }
        }
    }

    fn prefix_member(
        &self,
        id: Id,
        index: usize,
        model: &BTreeMap<String, u64>,
    ) -> Option<(String, u64)> {
        let id = self.prefix_conclusion(id)?;
        if model[self.members.get(&index)?] != 1 {
            return None;
        }
        let Expr::Prefix(rule) = &self.program.exprs[id].kind else {
            unreachable!()
        };
        Some((rule.binder.text.into(), model["ordinal"]))
    }

    fn check_prefix(&mut self, id: Id, rule: &Prefix<'s>, next: usize) -> Result<Symbol> {
        let at = self.program.exprs[id].at;
        if self.prefix_root != Some(id) || self.ordinal_name.is_some() {
            return Err(at.error(
                "E70",
                "symbolic all must be a whole claim or the conclusion of an implication",
            ));
        }
        if self.points.is_none() && self.proc.fp && (self.loop_names.is_some() || self.buffers.post)
        {
            self.points = Some(float::Pointwise::default());
        }
        if self
            .loop_names
            .as_ref()
            .is_some_and(|names| names.contains_key(rule.binder.text))
        {
            return Err(rule
                .binder
                .error("E11", "all index shadows a live loop binding"));
        }
        let upper = self.contract(rule.bound, None, next)?;
        let w = upper.ty.width;
        if !matches!(w, 32 | 64) || upper.ty.domain.is_some() {
            return Err(self.program.exprs[rule.bound]
                .at
                .error("E71", "symbolic all upper bound must be u32 or u64"));
        }
        // A single universally checked position is shared by all positive
        // clauses. It is not available in the expression defining the range.
        let k = self.variable("ordinal".into(), plain(32), "all.index".into());
        self.ordinal_name = Some(rule.binder.text);
        let value = self.contract(rule.predicate, Some(bool_ty()), next);
        self.ordinal_name = None;
        let value = value?;
        let pos = if w == 32 {
            k
        } else {
            format!("((_ zero_extend 32) {k})")
        };
        let active = self.define(1, format!("(bvult {pos} {})", upper.raw));
        self.selected_member = Some(format!(
            "(and {} (bvule {} {}) {active})",
            upper.defined,
            upper.raw,
            bv(u64::from(rule.maximum), w)
        ));
        Ok(Symbol {
            raw: format!("(=> {active} {})", value.raw),
            ty: bool_ty(),
            defined: format!(
                "(and {} (bvule {} {}) (=> {active} {}))",
                upper.defined,
                upper.raw,
                bv(u64::from(rule.maximum), w),
                value.defined
            ),
        })
    }

    fn contract(&mut self, id: Id, expected: Option<Type>, depth: usize) -> Result<Symbol> {
        if depth == 0 {
            self.prefix_root = self.prefix_conclusion(id);
            self.selected_member = None;
            self.differences.clear();
        }
        let expr = &self.program.exprs[id];
        let at = expr.at;
        if depth >= MAX_DEPTH {
            return Err(at.error("E90", "contract nesting limit exceeded"));
        }
        let next = depth + 1;
        let value = match &expr.kind {
            Expr::Prefix(rule) => self.check_prefix(id, rule, next)?,
            Expr::Interval(span) => {
                let x = self.contract(span.value, None, next)?;
                if span.ordered(x.ty.width, x.ty.domain).is_none() {
                    return Err(
                        at.error("E71", "range needs an integer and representable endpoints")
                    );
                }
                let test = interval_term(span, &x.raw, x.ty.width, signed(x.ty.domain));
                Symbol {
                    raw: self.define(1, test),
                    ty: bool_ty(),
                    defined: x.defined,
                }
            }
            Expr::Floating(inner) => self.fp_contract(at, *inner, expected, next)?,
            Expr::Fits(..)
            | Expr::Convert(..)
            | Expr::Neg(_)
            | Expr::Reference(..)
            | Expr::Is(..)
            | Expr::Wrap(..)
            | Expr::Unbox(_)
            | Expr::Code(_)
            | Expr::Not(_) => self.contract_unary(id, expected, next)?,
            Expr::Bits { .. } | Expr::Pack { .. } => self.contract_fields(id, expected, next)?,
            Expr::History(signal, position) => self.history(*signal, *position, next, false)?,
            Expr::Before(pair) => {
                if !self.smt.contains("; aid: event order\n") {
                    self.smt.push_str("; aid: event order\n");
                }
                let [(first, i), (second, j)] = **pair;
                let a = self.history(first, Some(i), next, true)?;
                let b = self.history(second, Some(j), next, true)?;
                Symbol {
                    raw: self.define(1, format!("(bvult {} {})", a.raw, b.raw)),
                    ty: bool_ty(),
                    defined: format!("(and {} {})", a.defined, b.defined),
                }
            }
            Expr::Binary(..) => self.contract_binary(id, expected, next)?,
            Expr::Call(..)
            | Expr::Choice(..)
            | Expr::Select(..)
            | Expr::Either(..)
            | Expr::Name
            | Expr::Literal(..)
            | Expr::Decimal(..)
            | Expr::Constant(..)
            | Expr::Acquire(..)
            | Expr::Outcome(..)
            | Expr::Old(..)
            | Expr::Index(..)
            | Expr::RowField(..)
            | Expr::Member(..) => self.contract_leaf(id, expected, next)?,
        };
        if floating(value.ty.domain) && !self.proc.fp {
            return Err(at.error("E18", "floating expression requires uses [fp]"));
        }
        if let Some(ty) = expected
            && (value.ty.width != ty.width || value.ty.domain != ty.domain)
        {
            return Err(at.error("E71", "postcondition operand type mismatch"));
        }
        Ok(value)
    }

    fn leading(&self) -> usize {
        self.obligations.len() + self.invariants.len()
    }

    fn count(&self) -> usize {
        (self.leading() + self.proc.ensures.len()).max(1)
    }

    fn unknown(
        self,
        position: Option<usize>,
        reason: Option<String>,
        groups: Option<&solver::Groups>,
        refinement: Option<&std::ops::Range<usize>>,
    ) -> Box<crate::Diagnostic> {
        let proc = self.proc;
        // A failed group is diagnosed in a fresh singleton context. Only
        // export the context that actually returned UNKNOWN.
        let grouped = groups.filter(|_| refinement.is_none());
        let start = refinement.map_or(0, |r| r.start);
        let span = position.map(|i| grouped.map_or(i..i + 1, |g| g.spans[i].clone()));
        let index = span.as_ref().map(|r| r.start);
        let last = span.as_ref().filter(|r| r.len() > 1).map(|r| r.end);
        let mut info = crate::InconclusiveProof {
            unproved_program: solver::queries_for(
                &self.smt,
                start..position.map_or(start, |i| i + 1),
                grouped,
            ),
            family: None,
            procedure: proc.name.text.to_owned(),
            phase: "entry",
            query: 1,
            claim: index.map(|i| i + 1),
            last_claim: last,
            first_condition: None,
            last_condition: None,
            refinement: refinement.is_some(),
            condition: None,
            requirements: None,
            call: None,
            callee: None,
            strategy: solver::plan_command(&self.smt, grouped),
            timeout_ms: solver::TIMEOUT_MS,
            reason_unknown: reason,
        };
        let (at, subject) = if let Some(i) = index {
            info.query = position.unwrap() - start + 1 + usize::from(!proc.requires.is_empty());
            if let Some(end) = last {
                let first = i + 1 - self.leading();
                let stop = end - self.leading();
                info.phase = "ensures_group";
                info.first_condition = Some(first);
                info.last_condition = Some(stop);
                (
                    self.program.exprs[proc.ensures[first - 1]].at,
                    format!("postconditions {first}..{stop}"),
                )
            } else if let Some(req) = self.obligations.get(i) {
                info.phase = "call";
                info.condition = Some(req.number);
                info.call = Some(req.call_id + 1);
                info.callee = Some(req.at.text.to_owned());
                (
                    req.at,
                    format!(
                        "call {} to {}, requirement {}",
                        req.call_id + 1,
                        req.at.text,
                        req.number
                    ),
                )
            } else if let Some(test) = self.invariants.get(i - self.obligations.len()) {
                info.phase = test.phase;
                info.condition = Some(test.number);
                (test.at, format!("{} condition {}", test.phase, test.number))
            } else if let Some(&id) = proc.ensures.get(i - self.leading()) {
                let n = i + 1 - self.leading();
                info.phase = "ensures";
                info.condition = Some(n);
                let mut subject = format!("postcondition {n}");
                if let Some(&(name, value)) = proc.families.get(&n) {
                    info.family = Some((name.to_owned(), value));
                    subject.push_str(&format!(" ({name}={value})"));
                }
                (self.program.exprs[id].at, subject)
            } else {
                info.phase = "coverage";
                (proc.name, "exit coverage".to_string())
            }
        } else {
            info.strategy = if self.smt.contains(solver::PRODUCT_CHECK) {
                solver::PRODUCT_CHECK
            } else {
                "(check-sat)"
            };
            info.requirements = Some(proc.requires.len());
            info.condition = (proc.requires.len() == 1).then_some(1);
            (
                proc.requires
                    .first()
                    .map_or(proc.name, |&id| self.program.exprs[id].at),
                "entry feasibility".to_string(),
            )
        };
        let reason = info
            .reason_unknown
            .as_ref()
            .map(|s| format!(" ({s})"))
            .unwrap_or_default();
        let mut err = at.error(
            "E74",
            format!(
                "solver returned unknown{reason} in {}, {subject}, query {}, {}, budget {} ms",
                info.procedure, info.query, info.strategy, info.timeout_ms
            ),
        );
        if let Some(end) = info.last_condition {
            err = err.note(
                self.program.exprs[proc.ensures[end - 1]].at,
                "last member of this proof group",
            );
        } else if let Some(req) = index.and_then(|i| self.obligations.get(i)) {
            err = err.note(
                req.declaration,
                format!("requirement {} declared here", req.number),
            );
        } else if index.is_none() {
            for &id in proc.requires.iter().skip(1) {
                err = err.note(
                    self.program.exprs[id].at,
                    "also part of the joint entry check",
                );
            }
        }
        err.proof = Some(Box::new(info));
        err
    }

    fn shorten(
        &self,
        at: Token<'s>,
        index: usize,
        limit: usize,
        names: &[String],
        mut model: BTreeMap<String, u64>,
    ) -> Result<BTreeMap<String, u64>> {
        let length = |values: &BTreeMap<String, u64>| -> Result<usize> {
            if self.reads.iter().any(|r| values[&r.active] > 1) {
                return Err(at.error("E74", "invalid acquisition reachability flag"));
            }
            Ok(self.reads[..limit]
                .iter()
                .filter(|r| values[&r.active] == 1)
                .count())
        };
        let mut high = length(&model)?;
        if high <= 1 {
            return Ok(model);
        }
        let terms = self.reads[..limit]
            .iter()
            .map(|r| r.active.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        let flag = format!("d{index}");
        let fixed = format!("{}(assert (= {flag} {}))\n", self.smt, bv(model[&flag], 32));
        let mut low = 0;
        // This extra query is only for presenting an already established
        // rejection. An inconclusive minimisation cannot accept a program.
        while low < high {
            let bound = low + (high - low) / 2;
            let query = format!(
                "{fixed}(assert (bvule (bvadd {terms}) {}))\n",
                bv(bound as u64, 32)
            );
            let Ok(result) = solver::replay_claim(&query, index, names) else {
                break;
            };
            let Some((failed, candidate)) = result else {
                low = bound + 1;
                continue;
            };
            let len = length(&candidate)?;
            if failed != index
                || candidate["coverage"] != 1
                || candidate["site"] >= self.exits.len() as u64
                || candidate[&flag] != model[&flag]
                || !(low..=bound).contains(&len)
            {
                return Err(at.error("E74", "inconsistent shorter counterexample"));
            }
            high = len;
            model = candidate;
        }
        Ok(model)
    }

    fn mark_member(&mut self, i: usize, guard: Option<String>) {
        if let Some(active) = guard {
            let name = format!("member{i}");
            writeln!(
                self.smt,
                "(define-fun {name} () (_ BitVec 32) (ite {active} #x00000001 #x00000000))"
            )
            .unwrap();
            self.members.insert(i, name);
        }
    }

    fn claim(&mut self, i: usize, cond: Symbol) {
        writeln!(
            self.smt,
            "(define-fun d{i} () (_ BitVec 32) (ite {} #x00000001 #x00000000))",
            cond.defined
        )
        .unwrap();
        writeln!(
            self.smt,
            "(define-fun claim{i} () Bool (and (= coverage #x00000001) (= d{i} #x00000001) {}))",
            cond.raw
        )
        .unwrap();
    }

    fn check_calls(&mut self) -> Result<()> {
        // Instantiate only contracts of previously verified callees. A failed
        // requirement must never enable an assumption about the return value.
        for (call_id, call) in std::mem::take(&mut self.pending).into_iter().enumerate() {
            let function = self
                .program
                .procs
                .iter()
                .find(|p| p.name.text == call.at.text)
                .expect("checked function");
            for (i, ((token, ty), argument)) in function.params.iter().zip(call.actual).enumerate()
            {
                let term = match argument {
                    Argument::Word(term) => term,
                    Argument::Buffer(root, before) => {
                        let writes = function
                            .effects
                            .iter()
                            .any(|e| e.name.text == token.text && e.at.text == "write");
                        self.buffers.formals.insert(
                            token.text,
                            memory::Snapshot {
                                root,
                                before,
                                after: before + usize::from(writes),
                                position: (!function.requires.is_empty()).then_some((call_id, i)),
                            },
                        );
                        continue;
                    }
                    Argument::Block(root) => {
                        self.block_loans.insert(
                            token.text,
                            BlockLoan {
                                ty: *ty,
                                root,
                                diagnostic: (!function.requires.is_empty()).then_some((call_id, i)),
                            },
                        );
                        continue;
                    }
                    Argument::Loan(fields, _) => {
                        if !function.requires.is_empty() {
                            for (j, term) in fields.iter().enumerate() {
                                let key = format!("arg{}_{i}_{j}", call_id + 1);
                                let label = ty.cell_label(&self.program.records, token.text, j);
                                let field = ty.element(&self.program.records, j as u64);
                                writeln!(
                                    self.smt,
                                    "(define-fun {key} () {} {term})",
                                    sort(field.width)
                                )
                                .unwrap();
                                if signed(field.domain) {
                                    self.signed_names.insert(key.clone(), field.width);
                                } else if floating(field.domain) {
                                    self.float_names.insert(key.clone(), field.width);
                                }
                                self.arguments.insert(key, (call_id, label));
                            }
                        }
                        self.loans.insert(token.text, (*ty, fields));
                        continue;
                    }
                };
                if !function.requires.is_empty() {
                    let key = format!("arg{}_{i}", call_id + 1);
                    writeln!(self.smt, "(define-fun {key} () {} {term})", sort(ty.width)).unwrap();
                    if ty.width == 1 {
                        self.boolean_names.insert(key.clone());
                    } else if signed(ty.domain) {
                        self.signed_names.insert(key.clone(), ty.width);
                    } else if floating(ty.domain) {
                        self.float_names.insert(key.clone(), ty.width);
                    }
                    self.arguments.insert(key, (call_id, token.text.to_owned()));
                }
                self.bindings.insert(token.text, Symbol::new(term, *ty));
            }
            self.bindings.insert(
                "result",
                Symbol::new(call.result, Type::scalar(function.result, function.returns)),
            );
            let mut guards = vec![call.path.clone()];
            for (index, &id) in function.requires.iter().enumerate() {
                let v = self.contract(id, Some(bool_ty()), 0)?;
                let guarded = Symbol {
                    raw: format!("(=> {} {})", call.path, v.raw),
                    ty: bool_ty(),
                    defined: format!("(=> {} {})", call.path, v.defined),
                };
                self.claim(self.obligations.len(), guarded);
                self.obligations.push(Requirement {
                    call_id,
                    at: call.at,
                    declaration: self.program.exprs[id].at,
                    number: index + 1,
                    reads: call.reads,
                });
                guards.extend([v.defined, v.raw]);
            }
            let guard = guards.join(" ");
            self.edits = call.edits;
            self.buffers.post = true;
            for &id in &function.ensures {
                let v = self.contract(id, Some(bool_ty()), 0)?;
                writeln!(
                    self.smt,
                    "(assert (=> (and {guard}) (and {} {})))",
                    v.defined, v.raw
                )
                .unwrap();
            }
            self.bindings.clear();
            self.buffers.formals.clear();
            self.buffers.post = false;
            self.loans.clear();
            self.edits.clear();
            self.block_loans.clear();
        }
        Ok(())
    }

    fn build(
        program: &'a Program<'s>,
        proc: &'a Procedure<'s>,
        widths: &'a Widths,
    ) -> Result<Self> {
        let mut proof = Self {
            pending: Vec::new(),
            loans: BTreeMap::new(),
            edits: BTreeMap::new(),
            regions: BTreeMap::new(),
            buffers: memory::Memory::default(),
            block_loans: BTreeMap::new(),
            arguments: BTreeMap::new(),
            signed_names: BTreeMap::new(),
            boolean_names: BTreeSet::new(),
            float_names: BTreeMap::new(),
            obligations: Vec::new(),
            bindings: BTreeMap::new(),
            program,
            proc,
            widths,
            params: BTreeMap::new(),
            input: BTreeMap::new(),
            exits: Vec::new(),
            steps: Vec::new(),
            invariants: Vec::new(),
            fp_counters: Vec::new(),
            loop_names: None,
            loop_memory: BTreeMap::new(),
            prefix_root: None,
            ordinal_name: None,
            selected_member: None,
            members: BTreeMap::new(),
            status_filters: Vec::new(),
            quotients: BTreeMap::new(),
            differences: BTreeMap::new(),
            fp_equalities: Vec::new(),
            zero_cases: None,
            points: (proc.fp && !proc.projections.is_empty()).then(float::Pointwise::default),
            word_classes: false,
            early_finite: false,
            store_paths: BTreeMap::new(),
            unwritten: BTreeMap::new(),
            serial: 0,
            reads: Vec::new(),
            cursors: BTreeMap::new(),
            selections: BTreeMap::new(),
            prefixes: BTreeMap::new(),
            indexed_history: false,
            symbolic_product: false,
            smt: format!(
                "(set-logic {})\n(set-option :timeout {})\n",
                if proc.fp { "QF_FPBV" } else { "QF_BV" },
                solver::TIMEOUT_MS
            ),
        };
        proof.word_classes = proc.fp
            && proc
                .ensures
                .iter()
                .any(|&id| proof.prefix_conclusion(id).is_some());
        let mut state = State {
            on: "true".into(),
            ..State::default()
        };
        for (i, (token, ty)) in proc.params.iter().enumerate() {
            proof.params.insert(token.text, (i, *ty));
            if ty.kind == Kind::Signal {
                let zero = bv(0, ty.width);
                state.cursors.insert(
                    token.text,
                    Cursor {
                        count: zero.clone(),
                        last: zero,
                    },
                );
            }
            if ty.kind == Kind::Int {
                let term = proof.variable(format!("p{i}"), *ty, token.text.to_owned());
                state.names.insert(token.text, term);
            }
        }
        for &id in &proc.requires {
            let cond = proof.contract(id, Some(bool_ty()), 0)?;
            writeln!(proof.smt, "(assert (and {} {}))", cond.defined, cond.raw).unwrap();
        }
        if !proc.requires.is_empty() {
            let check = if proof.symbolic_product {
                solver::PRODUCT_CHECK
            } else {
                "(check-sat)"
            };
            writeln!(proof.smt, "{check}").unwrap();
        }
        let after_entry = proof.smt.len();
        if proof.walk(state, &proc.body)?.is_some() || proof.exits.is_empty() {
            return Err(proc.name.error("E74", "incomplete symbolic execution"));
        }
        if proof.reads.len() > u32::MAX as usize {
            return Err(proc
                .name
                .error("E74", "acquire history exceeds its static bound"));
        }
        // The sum of exit indicators must be one on every input. Accumulate
        // with Boolean definitions so that no fixed-width counter can wrap.
        let mut some = "false".to_string();
        let mut overlap = "false".to_string();
        for i in 0..proof.exits.len() {
            let path = proof.exits[i].path.on.clone();
            overlap = proof.define(1, format!("(or {overlap} (and {path} {some}))"));
            some = proof.define(1, format!("(or {path} {some})"));
        }
        let returned = some.clone();
        for i in 0..proof.steps.len() {
            let path = proof.steps[i].clone();
            overlap = proof.define(1, format!("(or {overlap} (and {path} {some}))"));
            some = proof.define(1, format!("(or {path} {some})"));
        }
        writeln!(proof.smt,"(define-fun coverage () (_ BitVec 32) (ite (and {some} (not {overlap})) #x00000001 #x00000000))").unwrap();
        let mut ret = bv(0, proc.result);
        let mut site = bv(0, 32);
        for (i, exit) in proof.exits.iter().enumerate().rev() {
            ret = format!("(ite {} {} {ret})", exit.path.on, exit.result);
            site = format!("(ite {} {} {site})", exit.path.on, bv(i as u64, 32));
        }
        writeln!(proof.smt, "(define-fun ret () {} {ret})", sort(proc.result)).unwrap();
        writeln!(proof.smt, "(define-fun site () (_ BitVec 32) {site})").unwrap();
        // A terminal arm contributes its own count, including reads in
        // the expression returned from that exit.
        for &(token, ty) in &proc.params {
            let name = token.text;
            if ty.kind != Kind::Signal {
                continue;
            }
            let mut cursor = Cursor {
                count: bv(0, ty.width),
                last: bv(0, ty.width),
            };
            for exit in proof.exits.iter().rev() {
                let on = &exit.path.on;
                let here = &exit.path.cursors[name];
                cursor.count = format!("(ite {on} {} {})", here.count, cursor.count);
                cursor.last = format!("(ite {on} {} {})", here.last, cursor.last);
            }
            cursor.count = proof.define(ty.width, cursor.count);
            cursor.last = proof.define(ty.width, cursor.last);
            proof.cursors.insert(name, cursor);
        }
        proof.buffers.check(proc.name)?;
        proof.check_calls()?;
        for i in 0..proof.invariants.len() {
            let check = proof.invariants[i].check.clone();
            let guard = proof.invariants[i].member.take();
            proof.mark_member(i + proof.obligations.len(), guard);
            proof.claim(i + proof.obligations.len(), check);
        }
        if proc.ensures.is_empty() && proof.leading() == 0 {
            proof.claim(0, Symbol::new("true".into(), bool_ty()));
        }
        if !proc.fp
            && !proof.invariants.is_empty()
            && proof.obligations.is_empty()
            && proc.ensures.is_empty()
            && proc.requires.is_empty()
            && proof.smt.contains("(bvsdiv ")
        {
            proof.smt.push_str("; aid: induction only\n");
        }
        let has_prefix = proof.input.contains_key("ordinal");
        if proc.fp && has_prefix && !proc.families.is_empty() {
            proof.smt.push_str("; aid: fp prefix members\n");
        }
        for (i, id) in proc.ensures.iter().enumerate() {
            let mut cond = proof.contract(*id, None, 0)?;
            let guard = proof.selected_member.take();
            proof.mark_member(i + proof.leading(), guard);
            if cond.ty.width != 1 {
                return Err(program.exprs[*id]
                    .at
                    .error("E71", "postcondition must have type bool"));
            }
            if !proof.steps.is_empty() {
                cond.defined = format!("(=> {returned} {})", cond.defined);
                cond.raw = format!("(=> {returned} {})", cond.raw);
            }
            // The caller or induction hypothesis is universal in the
            // position. Each closed, statically expanded member can use
            // its own instance. A global equality would make two different
            // members inconsistent and could hide a failed grouped check.
            if has_prefix
                && let Some(&(_, position)) = proc.families.get(&(i + 1))
                && proof.prefix_conclusion(*id).is_none()
            {
                let selected = format!("(= ordinal {})", bv(position, 32));
                cond.defined = format!("(=> {selected} {})", cond.defined);
                cond.raw = format!("(=> {selected} {})", cond.raw);
            }
            proof.claim(i + proof.leading(), cond);
        }
        proof.buffers.check(proc.name)?;
        proof.finish_points(after_entry)?;
        Ok(proof)
    }
}

pub fn verify<'s>(
    program: &Program<'s>,
    proc: &Procedure<'s>,
    widths: &Widths,
    group_size: usize,
    mut cache: Option<&mut crate::revisions::Cache>,
) -> Result<Snapshot> {
    let proof = Proof::build(program, proc, widths)?;
    let count = proof.count();
    let origin = proc
        .requires
        .first()
        .map(|&id| program.exprs[id].at)
        .or_else(|| proof.obligations.first().map(|o| o.at))
        .or_else(|| proof.invariants.first().map(|o| o.at))
        .or_else(|| proc.ensures.first().map(|&id| program.exprs[id].at))
        .unwrap_or(proc.name);
    let names: Vec<_> = proof
        .input
        .keys()
        .cloned()
        .chain(proof.buffers.labels.keys().cloned())
        .chain(proof.reads.iter().map(|read| read.active.clone()))
        .chain(proof.arguments.keys().cloned())
        .chain(proof.members.values().cloned())
        .chain(["ret".into(), "site".into(), "coverage".into()])
        .chain((0..count).map(|i| format!("d{i}")))
        .collect();
    let groups = solver::Groups::new(count, proof.leading(), group_size)
        .map_err(|message| origin.error("E74", message))?;
    let snapshot = || Snapshot {
        name: proc.name.text.to_owned(),
        entry_requirements: proc.requires.len(),
        call_checks: proof.obligations.len(),
        invariant_checks: proof.invariants.len(),
        count,
        query: if let Some(layout) = groups.as_ref() {
            solver::queries_for(&proof.smt, 0..layout.spans.len(), Some(layout))
        } else {
            solver::queries(&proof.smt, count)
        },
    };
    // The full typed proof has already been regenerated. Only an exact
    // match can suppress a solver call. Reuse no AST, widths or IR.
    let prepared = if let Some(cache) = cache.as_deref_mut() {
        let current = snapshot();
        if cache.lookup(&current, &names, proof.leading()) {
            return Ok(current);
        }
        Some(current)
    } else {
        None
    };
    let mut refinement = None;
    let answer = match &groups {
        None => solver::solve(&proof.smt, count, &names),
        Some(plan) => match solver::solve_grouped(&proof.smt, &names, plan) {
            Err(error) => Err(error),
            Ok(None) => Ok(None),
            Ok(Some(solver::Hit::Member(index, words))) => Ok(Some((index, words))),
            Ok(Some(solver::Hit::Group(span))) => {
                refinement = Some(span.clone());
                match solver::diagnose(&proof.smt, span.clone(), &names) {
                    Ok(Some((i, words))) if span.contains(&i) => Ok(Some((i, words))),
                    Err(error) => Err(error),
                    _ => {
                        return Err(origin
                            .error("E74", "group failure not confirmed by an individual claim"));
                    }
                }
            }
        },
    };
    let result = match answer {
        Ok(result) => result,
        Err(solver::Failure::Infeasible) => {
            if refinement.is_some() {
                return Err(origin.error("E74", "entry became infeasible during group diagnosis"));
            }
            return Err(origin.error("E75", "unsatisfiable precondition"));
        }
        Err(solver::Failure::Unknown { index, reason }) => {
            return Err(proof.unknown(index, reason, groups.as_ref(), refinement.as_ref()));
        }
        Err(solver::Failure::WitnessUnknown {
            claim,
            index,
            reason,
        }) => {
            return Err(proof.unknown(index, reason, None, Some(&(claim..claim + 1))));
        }
        Err(solver::Failure::Error(message)) => return Err(origin.error("E74", message)),
    };
    if let Some((index, model)) = result {
        let requirement = proof.obligations.get(index);
        let invariant = index
            .checked_sub(proof.obligations.len())
            .and_then(|i| proof.invariants.get(i));
        let number = if let Some(r) = requirement {
            r.number
        } else if let Some(test) = invariant {
            test.number
        } else {
            index - proof.leading() + 1
        };
        let at = if let Some(r) = requirement {
            r.at
        } else if let Some(test) = invariant {
            test.at
        } else {
            proc.ensures
                .get(number - 1)
                .map(|&id| program.exprs[id].at)
                .unwrap_or(origin)
        };
        if model["coverage"] != 1 {
            return Err(at.error("E74", "expected exactly one reachable exit per input"));
        }
        if model["site"] >= proof.exits.len() as u64 {
            return Err(at.error("E74", "invalid exit in counterexample"));
        }
        if proof.members.get(&index).is_some_and(|key| model[key] > 1) {
            return Err(at.error("E74", "invalid symbolic family witness"));
        }
        let cause = match model[&format!("d{index}")] {
            0 => "undefined",
            1 => "false",
            _ => return Err(at.error("E74", "invalid definedness flag")),
        };
        let limit = requirement.map_or(proof.reads.len(), |r| r.reads);
        let model = proof.shorten(at, index, limit, &names, model)?;
        let render = |key: &String| match proof.signed_names.get(key) {
            Some(&w) => numeric::value(model[key], w).to_string(),
            None if proof.boolean_names.contains(key) => (model[key] == 1).to_string(),
            None if proof.float_names.contains_key(key) => format!(
                "0x{:0width$x}",
                model[key],
                width = usize::from(proof.float_names[key] / 4)
            ),
            None => model[key].to_string(),
        };
        let exit = &proof.exits[model["site"] as usize];
        let mut inputs: BTreeMap<_, _> = proof
            .input
            .iter()
            .filter(|(k, _)| *k != "ordinal" && !k.starts_with(['c', 'a']))
            .filter_map(|(key, name)| {
                proof
                    .buffer_label(key, name, &model)
                    .map(|label| (label, render(key)))
            })
            .collect();
        let mut observations: BTreeMap<String, Vec<String>> = proof
            .params
            .iter()
            .filter(|(_, (_, ty))| ty.kind == Kind::Signal)
            .map(|(&name, _)| (name.to_owned(), Vec::new()))
            .collect();
        let mut acquire_order = Vec::new();
        for site in &proof.reads[..limit] {
            if model[&site.active] == 1 {
                let value = model[&site.symbol].to_string();
                observations
                    .get_mut(site.signal)
                    .expect("checked signal")
                    .push(value.clone());
                acquire_order.push(site.signal.to_owned());
                inputs.insert(
                    format!("acquire({})#{}", site.signal, acquire_order.len()),
                    value,
                );
            }
        }
        let position = invariant.map(|test| {
            let k = if test.phase == "invariant_base" {
                0
            } else {
                model[&test.symbol]
            };
            inputs.insert(test.label.clone(), k.to_string());
            (test.phase, k)
        });
        let mut detail = if inputs.is_empty() {
            "no inputs".to_string()
        } else {
            inputs
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        if !observations.is_empty() {
            detail.push_str("\nobservations: ");
            detail.push_str(
                &observations
                    .iter()
                    .map(|(name, words)| format!("{name}=[{}]", words.join(", ")))
                    .collect::<Vec<_>>()
                    .join(", "),
            );
        }
        let ret = model["ret"];
        let result = if proc.result == 1 {
            (ret == 1).to_string()
        } else if signed(proc.returns) {
            numeric::value(ret, proc.result).to_string()
        } else if floating(proc.returns) {
            format!("0x{ret:0width$x}", width = usize::from(proc.result / 4))
        } else {
            ret.to_string()
        };
        let label = proc
            .returns
            .and_then(|id| {
                let domain = &program.domains[id];
                domain.variants.iter().find_map(|(name, &value)| {
                    (value == ret).then(|| format!("{}.{name}", domain.name))
                })
            })
            .unwrap_or_else(|| result.clone());
        let mut call = None;
        let mut family = None;
        let modular = !proof.steps.is_empty() || proof.input.keys().any(|k| k.starts_with('c'));
        let mut error = if let Some(req) = requirement {
            let arguments: BTreeMap<_, _> = proof
                .arguments
                .iter()
                .filter(|(_, pair)| pair.0 == req.call_id)
                .filter_map(|(key, (_, name))| {
                    proof
                        .buffer_label(key, name, &model)
                        .map(|label| (label, render(key)))
                })
                .collect();
            let actual = arguments
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            call = Some(crate::diagnostic::CallFailure {
                callee: at.text.to_string(),
                requirement_line: req.declaration.line,
                arguments,
            });
            let context = if proof.steps.is_empty() {
                "on a reachable call"
            } else {
                "in the induction model"
            };
            at.error(
                "E76",
                format!("{} requirement {number} is {cause} {context}", at.text),
            )
            .note(
                req.declaration,
                format!("required here for {}({actual})", at.text),
            )
        } else if let Some(test) = invariant {
            let phase = if test.phase == "invariant_base" {
                "initialization"
            } else {
                "preservation"
            };
            let k = position.expect("invariant index").1;
            let mut issue = at
                .error(
                    "E88",
                    format!("invariant {number} is {cause} during {phase}"),
                )
                .note(test.index, format!("{}={k}", test.index.text));
            if let Some((name, point)) = proof.prefix_member(test.clause, index, &model) {
                issue = issue.note(at, format!("{name}={point}"));
                family = Some((name, point));
            }
            issue
        } else {
            let mut subject = format!("postcondition {number}");
            if let Some(&(name, value)) = proc.families.get(&number) {
                family = Some((name.to_owned(), value));
                subject.push_str(&format!(" ({name}={value})"));
            } else if let Some((name, value)) =
                proof.prefix_member(proc.ensures[number - 1], index, &model)
            {
                subject.push_str(&format!(" ({name}={value})"));
                family = Some((name, value));
            }
            let context = if !proof.steps.is_empty() {
                "in the induction model"
            } else if modular {
                "in the modular call model"
            } else {
                "for a reachable input"
            };
            at.error("E72", format!("{subject} is {cause} {context}"))
                .note(exit.at, format!("exit with result {label}"))
        }
        .note(
            proc.name,
            if !proof.steps.is_empty() {
                format!("induction model: {detail}")
            } else if modular && requirement.is_none() {
                format!("modular call model: {detail}")
            } else {
                format!("counterexample: {detail}")
            },
        );
        error.counterexample = Some(crate::Counterexample {
            invariant: position,
            family,
            call,
            modular,
            condition: number,
            cause,
            inputs,
            observations,
            acquire_order,
            result,
            exit_line: exit.at.line,
            actions: exit
                .actions
                .iter()
                .map(|(op, n)| (op.to_string(), n.to_string()))
                .collect(),
        });
        return Err(error);
    }
    let verified = prepared.unwrap_or_else(snapshot);
    if let Some(cache) = cache {
        cache.admit(&verified, &names, proof.leading());
    }
    Ok(verified)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Target, check, lexer::Lexer, parser};

    fn lower(source: &str) -> String {
        let program = parser::parse(Lexer::new(source)).unwrap();
        let checked = check::verify(&program, Target::Aarch64, false, 1, None).unwrap();
        assert!(checked.proofs.is_empty());
        Proof::build(&program, &program.procs[0], &checked.widths)
            .unwrap()
            .smt
    }

    #[test]
    fn chronological_sites_keep_global_positions_and_stop_at_siblings() {
        let source =
            "proc f(a:signal<u32>,b:signal<u64>,mode:u32)->u32 uses[acquire(a),acquire(b)]{
            for i in 0..7 {let x=acquire(a); let y=acquire(b);}
            if mode==0 {let v=acquire(a);} else {let w=acquire(a);}
            let z=acquire(b); return acquire(a);
        }";
        let program = parser::parse(Lexer::new(source)).unwrap();
        let checked = check::verify(&program, Target::Aarch64, false, 1, None).unwrap();
        let proof = Proof::build(&program, &program.procs[0], &checked.widths).unwrap();
        assert_eq!(proof.reads.len(), 18);
        assert_eq!(
            fixed_prefix(&proof.reads, "a", 32),
            [0, 2, 4, 6, 8, 10, 12, 14]
        );
        assert_eq!(
            fixed_prefix(&proof.reads, "b", 64),
            [1, 3, 5, 7, 9, 11, 13, 16]
        );
    }

    #[test]
    fn known_indices_name_exactly_the_selected_word() {
        for width in [32, 64] {
            for size in 1..=64 {
                for k in 0..size {
                    for (decl, index) in [
                        (String::new(), k.to_string()),
                        (format!("const I:u32={k};"), "I".into()),
                        (format!("const I:u64={k};"), "I".into()),
                    ] {
                        let query = lower(&format!(
                            "{decl}proc f(a:view<u{width},{size}>)->u{width} uses[read(a)]{{return a[{index}];}}"
                        ));
                        assert_eq!(query.matches("(declare-const m0_").count(), 1);
                        assert!(
                            query.contains(&format!("(declare-const m0_{k} (_ BitVec {width}))"))
                        );
                        assert!(query.contains(&format!(
                            "(define-fun ret () (_ BitVec {width}) (ite true m0_{k} (_ bv0 {width})))"
                        )));
                    }
                }
            }
        }
    }

    #[test]
    fn displaced_frame_includes_both_endpoints_and_excludes_neighbours() {
        for offset in ["base + i", "i + 24"] {
            for j in [0, 7, 23, 24, 25, 30, 31, 32] {
                let source = format!(
                    "proc f(a:edit buffer<u32,33>,base:u32)->u32 uses[read(a),write(a)]
                    ensures[a[{j}]==old(a[{j}])] {{
                    guard base==24 else return 1;
                    for i in 0..8 invariant[i<=8] {{
                        let dest={offset}; a[dest]=9;
                    }}
                    return 0;
                }}"
                );
                let error = crate::compile(&source, Target::Aarch64)
                    .err()
                    .map(|e| e.code);
                assert_eq!(
                    error,
                    (24..32).contains(&j).then_some("E72"),
                    "{offset}, cell {j}"
                );
            }
        }
    }

    #[test]
    fn constant_reads_observe_the_latest_store_through_aliases() {
        let query = lower(
            "proc f(a:edit view<u32,64>,x:u32)->u32 uses[read(a),write(a)]{
            edit a as w {w[63]=x;} loan a as r {return r[63];}}",
        );
        assert!(!query.contains("(declare-const m0_"));
        assert!(query.contains("(define-fun ret () (_ BitVec 32) (ite true p1 (_ bv0 32)))"));
    }

    #[test]
    fn dynamic_index_keeps_every_choice_and_one_observation() {
        let query = lower(
            "proc f(a:view<u32,64>,s:signal<u64>)->u32 uses[read(a),acquire(s)]{
            return a[acquire(s)&63];}",
        );
        assert_eq!(query.matches("(declare-const m0_").count(), 64);
        assert_eq!(query.matches("(define-fun live").count(), 1);
        assert_eq!(query.matches("(ite (= ").count(), 64);
    }
}
