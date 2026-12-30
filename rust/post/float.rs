//! Independent SMT-LIB for scalar IEEE operations. User expressions never
//! see the chosen bit pattern of the solver's single NaN value.
use super::*;

fn layout(w: u8) -> &'static str {
    match w {
        32 => "8 24",
        64 => "11 53",
        _ => unreachable!("checked FP width"),
    }
}
fn as_float(word: &str, w: u8) -> String {
    format!("((_ to_fp {}) {word})", layout(w))
}

#[derive(Default)]
pub(super) struct Pointwise {
    operations: Vec<Operation>,
    cases: Vec<String>,
    addresses: BTreeMap<(u8, String), String>,
}

struct Operation {
    width: u8,
    op: String,
    left: String,
    right: String,
}

fn magnitude(w: u8, x: &str) -> String {
    format!("(bvand {x} {})", bv((1u64 << (w - 1)) - 1, w))
}

fn infinity(w: u8) -> String {
    let infinity = if w == 32 {
        0x7f80_0000
    } else {
        0x7ff0_0000_0000_0000
    };
    bv(infinity, w)
}

fn nan(w: u8, x: &str) -> String {
    format!("(bvugt {} {})", magnitude(w, x), infinity(w))
}

fn finite(w: u8, x: &str) -> String {
    format!("(bvult {} {})", magnitude(w, x), infinity(w))
}

fn equality(w: u8, x: &str, y: &str) -> String {
    let zero = bv(0, w);
    format!(
        "(or (and (= {x} {y}) (not {})) (and (= {} {zero}) (= {} {zero})))",
        nan(w, x),
        magnitude(w, x),
        magnitude(w, y)
    )
}

pub(super) fn zero_alternatives(w: u8, x: &str, y: &str) -> Option<[String; 2]> {
    let positive = bv(0, w);
    let negative = bv(1u64 << (w - 1), w);
    for (literal, value) in [(x, y), (y, x)] {
        if literal == positive || literal == negative {
            return Some([
                format!("(= {value} {positive})"),
                format!("(= {value} {negative})"),
            ]);
        }
    }
    None
}

/// This equivalence has one NaN class and one zero class. It is not
/// bitwise equality and cannot replace an operand of a rounded operation.
pub(super) fn equal_or_both_nan(w: u8, x: &str, y: &str) -> String {
    let zero = bv(0, w);
    format!(
        "(or (= {x} {y}) (and (= {} {zero}) (= {} {zero})) (and {} {}))",
        magnitude(w, x),
        magnitude(w, y),
        nan(w, x),
        nan(w, y)
    )
}

fn ordered(op: &str, w: u8, x: &str, y: &str) -> String {
    let pred = match op {
        "<" => "bvult",
        "<=" => "bvule",
        ">" => "bvugt",
        ">=" => "bvuge",
        _ => unreachable!("ordered predicate"),
    };
    let zero = bv(0, w);
    let high = bv(1u64 << (w - 1), w);
    let key = |v: &str| {
        format!(
            "(ite (= {} {zero}) {high} (ite (bvslt {v} {zero}) (bvnot {v}) (bvor {v} {high})))",
            magnitude(w, v)
        )
    };
    format!(
        "(and (not {}) (not {}) ({pred} {} {}))",
        nan(w, x),
        nan(w, y),
        key(x),
        key(y)
    )
}

/// Delay the expensive FP assertions until the selected tactic is active.
/// For each claim C, ¬(H => C) has precisely the original models H ∧ ¬C.
/// Entry feasibility precedes this section and keeps its own assumptions.
pub(super) fn scope_premises(
    program: &mut String,
    start: usize,
    count: usize,
) -> std::result::Result<(), &'static str> {
    let body = &program[start..];
    let mut scoped = String::new();
    let mut required = Vec::new();
    let mut claims = Vec::new();
    for line in body.lines() {
        if let Some(assertion) = line.strip_prefix("(assert ") {
            required.push(
                assertion
                    .strip_suffix(')')
                    .ok_or("malformed proof premise")?,
            );
        } else if line.starts_with("(define-fun claim") {
            claims.push(line);
        } else {
            writeln!(scoped, "{line}").unwrap();
        }
    }
    if required.is_empty() {
        return Ok(());
    }
    if claims.len() != count {
        return Err("incomplete pointwise proof");
    }
    writeln!(
        scoped,
        "; aid: scoped premises\n(define-fun premises () Bool (and {}))",
        required.join(" ")
    )
    .unwrap();
    for (i, c) in claims.iter().enumerate() {
        let header = format!("(define-fun claim{i} () Bool ");
        let expr = c
            .strip_prefix(&header)
            .and_then(|s| s.strip_suffix(')'))
            .ok_or("malformed pointwise claim")?;
        writeln!(scoped, "{header}(=> premises {expr}))").unwrap();
    }
    program.truncate(start);
    program.push_str(&scoped);
    Ok(())
}

fn examples<'a>(inputs: impl Iterator<Item = (&'a String, &'a u8)>) -> Vec<String> {
    // Sample only the input cells observed so far. Later addresses may
    // alias them and must not be forced to hold different values.
    let mut finite = Vec::new();
    let mut exceptional = Vec::new();
    for (i, (key, &w)) in inputs.take(8).enumerate() {
        let word = crate::real::integer(i as u64 + 2, false, w).unwrap();
        finite.push(format!("(= {key} {})", bv(word, w)));
        exceptional.push(format!("(= {key} {})", quiet_nan(w)));
    }
    if finite.is_empty() {
        return Vec::new();
    }
    let a = format!("(and {})", finite.join(" "));
    let b = format!("(and {})", exceptional.join(" "));
    vec![a, b]
}

fn cover(cases: &[String]) -> Option<String> {
    // Cover every remaining input, even when all earlier cases are infeasible.
    let p = cases.join(" ");
    (!p.is_empty()).then(|| format!("(assert (or {p} (not (or {p}))))"))
}

fn partition<'a>(
    mut cases: Vec<String>,
    cells: impl Iterator<Item = (&'a String, &'a u8)>,
) -> Option<String> {
    let zero: Vec<_> = cells
        .take(16)
        .map(|(key, &w)| format!("(= {key} {})", bv(0, w)))
        .collect();
    if !zero.is_empty() {
        cases.push(format!("(and {})", zero.join(" ")));
    }
    cover(&cases)
}

impl Proof<'_, '_> {
    /// Keep a bounded set of entry words compared to literals by a branch.
    /// These are candidates only. IEEE equality still distinguishes NaN
    /// and equates the two zero encodings according to the original law.
    pub(super) fn literal_case(&mut self, a: &str, b: &str) {
        if self.fp_equalities.len() >= 8 {
            return;
        }
        for (key, literal) in [(a, b), (b, a)] {
            if self.float_names.contains_key(key)
                && self.input.contains_key(key)
                && literal.starts_with("(_ bv")
            {
                let test = format!("(= {key} {literal})");
                if !self.fp_equalities.contains(&test) {
                    self.fp_equalities.push(test);
                }
            }
        }
    }

    fn scalar_quotients(&mut self) {
        let mut pairs = self.quotients.values();
        let Some(first) = pairs.next() else { return };
        if pairs.all(|other| other == first) {
            return;
        }
        let names = self
            .float_names
            .iter()
            .filter(|(k, _)| self.input.contains_key(*k) && k.starts_with(['m', 'p']));
        let mut fractions = Vec::new();
        let mut integers = Vec::new();
        for (i, (key, &w)) in names.take(8).enumerate() {
            let n = crate::real::integer(i as u64 + 2, false, w).unwrap();
            fractions.push(format!("(= {key} {})", quarter(w)));
            integers.push(format!("(= {key} {})", bv(n, w)));
        }
        if !fractions.is_empty() {
            let a = format!("(and {})", fractions.join(" "));
            let b = format!("(and {})", integers.join(" "));
            let mut cases = vec![a, b];
            cases.extend(self.fp_equalities.iter().cloned());
            writeln!(
                self.smt,
                "; aid: scalar quotients\n{}",
                cover(&cases).unwrap()
            )
            .unwrap();
        }
    }

    fn alternating(&self) -> Option<String> {
        if !self.input.contains_key("ordinal") || self.points.as_ref()?.addresses.is_empty() {
            return None;
        }
        // Bias one witness towards neighbouring cells of different magnitude.
        // 2**precision and 1/4 are exactly representable. Address parity
        // ensures consistency between reads, including symbolic aliases.
        let mut terms = Vec::new();
        // m... are initial cells only. A later bound cell or a call
        // summary must remain independent of the entry state.
        let names = self.float_names.iter().filter(|(k, _)| {
            self.input.contains_key(*k) && (k.starts_with("buf") || k.starts_with(['p', 'm']))
        });
        for (key, &w) in names.take(32) {
            let small = quarter(w);
            let value = if key.starts_with("buf")
                && !self.buffers.labels[&format!("addr_{key}")].1.writable()
            {
                let precision = if w == 32 { 24 } else { 53 };
                let big = bv(
                    crate::real::integer(1u64 << precision, false, w).unwrap(),
                    w,
                );
                format!("(ite (= ((_ extract 0 0) addr_{key}) #b0) {big} {small})")
            } else {
                small
            };
            terms.push(format!("(= {key} {value})"));
        }
        for (i, (_, ty)) in self.proc.params.iter().take(16).enumerate() {
            if ty.kind == Kind::Int && ty.domain.is_none() {
                terms.push(format!("(= p{i} {})", bv(i as u64, ty.width)));
            }
        }
        terms.push(format!("(= ordinal {})", bv(0, 32)));
        Some(format!("(and {})", terms.join(" ")))
    }

    /// Attempt a nonzero index after preceding counted loops. Keep
    /// shape parameters and all intermediate memory unconstrained.
    fn later_step(&self) -> Option<String> {
        if self.points.as_ref()?.addresses.is_empty()
            || !self.input.contains_key("ordinal")
            || self.fp_counters.len() > 16
        {
            return None;
        }
        let ((counter, _), previous) = self.fp_counters.split_last()?;
        let names = self.float_names.iter().filter(|(k, _)| {
            self.input.contains_key(*k) && (k.starts_with("buf") || k.starts_with('p'))
        });
        if previous.is_empty() && names.clone().filter(|(k, _)| k.starts_with('p')).count() < 2 {
            return None;
        }
        let mut terms = Vec::new();
        let mut scale = 0_u64;
        for (key, &w) in names.take(64) {
            let value = if key.starts_with('p') {
                // Exact powers 1/4, 1/2, 1, 2, 4 and 8 expose swapped coefficients.
                let (bias, fraction) = if w == 32 { (127, 23) } else { (1023, 52) };
                let word = (bias - 2 + scale % 6) << fraction;
                scale += 1;
                bv(word, w)
            } else {
                let large = bv(crate::real::integer(3, false, w).unwrap(), w);
                let small = quarter(w);
                format!("(ite (= ((_ extract 0 0) addr_{key}) #b0) {large} {small})")
            };
            terms.push(format!("(= {key} {value})"));
        }
        terms.push(format!("(= ordinal {})", bv(1, 32)));
        for (name, bound) in previous {
            terms.push(format!("(= {name} {bound})"));
        }
        terms.push(format!("(= {counter} {})", bv(1, 32)));
        Some(format!("(and {})", terms.join(" ")))
    }

    /// Two candidate assignments for a relation imported from a helper.
    /// Initial words at all observed aliases of one buffer agree. A cN
    /// symbol is a summary return, whereas cbufN is intermediate memory.
    fn call_cases(&self) -> Vec<String> {
        if !self.input.contains_key("ordinal") {
            return Vec::new();
        }
        let is_result = |key: &str| {
            key.strip_prefix('c')
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        };
        let names = self
            .float_names
            .iter()
            .filter(|(k, _)| {
                self.input.contains_key(*k)
                    && (k.starts_with(['p', 'm']) || k.starts_with("buf") || is_result(k))
            })
            .take(64);
        if !names.clone().any(|(k, _)| is_result(k)) {
            return Vec::new();
        }
        let mut sets = [Vec::new(), Vec::new()];
        for (key, &w) in names {
            let pair = if key.starts_with("buf") {
                let root = self.buffers.labels[&format!("addr_{key}")].0;
                let n = 1 + (self.params[root].0 % 32) as u64;
                [bv(crate::real::integer(n, false, w).unwrap(), w), bv(0, w)]
            } else if is_result(key) {
                [bv(crate::real::integer(1, false, w).unwrap(), w), bv(0, w)]
            } else {
                [quarter(w), quarter(w)]
            };
            for (terms, value) in sets.iter_mut().zip(pair) {
                terms.push(format!("(= {key} {value})"));
            }
        }
        sets.into_iter()
            .map(|terms| format!("(and {} (= ordinal {}))", terms.join(" "), bv(0, 32)))
            .collect()
    }

    pub(super) fn address_expression(&mut self, width: u8, text: String) -> String {
        if let Some(points) = &self.points
            && ["(bvadd ", "(bvmul ", "(bvsub ", "(bvurem ", "(bvudiv "]
                .iter()
                .any(|op| text.starts_with(op))
        {
            // This caches an expression on immutable words, never the loaded
            // value. Every read still selects the current version of memory.
            let key = (width, text);
            if let Some(symbol) = points.addresses.get(&key) {
                return symbol.clone();
            }
            let name = self.define(width, key.1.clone());
            self.points
                .as_mut()
                .unwrap()
                .addresses
                .insert(key, name.clone());
            return name;
        }
        self.define(width, text)
    }

    pub(super) fn finish_points(&mut self, after_entry: usize) -> Result<()> {
        if !self.proc.fp {
            return Ok(());
        }
        if self.points.is_none() && self.steps.is_empty() {
            // The guard of the zero relation may be inactive. Retain all
            // other assignments in the final alternative as well.
            if !self.quotients.is_empty()
                && let Some(cases) = &self.zero_cases
            {
                writeln!(
                    self.smt,
                    "; aid: scalar quotients\n{}",
                    cover(cases).unwrap()
                )
                .unwrap();
                return Ok(());
            }
            self.scalar_quotients();
            return Ok(());
        }
        let count = self.count();
        let body = &self.smt[after_entry..];
        let costly = body.contains("(fp.sqrt ") || body.contains("(fp.div ");
        let detailed = self
            .points
            .as_ref()
            .is_some_and(|p| !p.operations.is_empty());
        let control = !self.steps.is_empty()
            && !detailed
            && (costly
                || body.contains("(fp.mul ")
                    && (self.early_finite || body.contains("(fp.isInfinite ")));
        if costly
            || self
                .points
                .as_ref()
                .is_some_and(|p| detailed && !p.addresses.is_empty())
        {
            scope_premises(&mut self.smt, after_entry, count)
                .map_err(|why| self.proc.name.error("E74", why))?;
        }
        let cases = if control {
            self.smt.push_str("; aid: guarded FP loop\n");
            let names = self
                .float_names
                .iter()
                .filter(|(k, _)| self.input.contains_key(*k));
            let scalars = names.clone().filter(|(k, _)| k.starts_with('p'));
            let cells = names.filter(|(k, _)| k.starts_with("buf"));
            examples(scalars.chain(cells))
        } else if detailed {
            let alternating = self.alternating();
            let later = self.later_step();
            let mut cases = self.call_cases();
            let points = self.points.as_mut().expect("pointwise operations");
            if let Some(case) = alternating {
                points.cases.insert(0, case);
            }
            if let Some(case) = later {
                points.cases.insert(0, case);
            }
            cases.append(&mut points.cases);
            cases
        } else {
            return Ok(());
        };
        let cells = self.float_names.iter().filter(|(k, _)| {
            self.input.contains_key(*k) && (k.starts_with("buf") || k.starts_with("cbuf"))
        });
        if let Some(assertion) = partition(cases, cells) {
            writeln!(self.smt, "{assertion}").unwrap();
        }
        Ok(())
    }

    pub(super) fn real_unary(&mut self, op: &str, w: u8, x: &str) -> String {
        // The same classifier on the same word must use the same encoding
        // in an entry guard and a later symbolic postcondition.
        let words = self.points.is_some() || self.word_classes;
        if words && op == "is_nan" {
            nan(w, x)
        } else if words && op == "is_finite" {
            self.early_finite |= self.points.is_none();
            finite(w, x)
        } else {
            unary(op, w, x)
        }
    }

    pub(super) fn real_pair(&mut self, op: &str, w: u8, a: &str, b: &str) -> String {
        let Some(points) = &mut self.points else {
            return binary(op, w, a, b);
        };
        let known = &mut points.operations;
        match op {
            "==" => return equality(w, a, b),
            "!=" => return format!("(not {})", equality(w, a, b)),
            "<" | "<=" | ">" | ">=" => return ordered(op, w, a, b),
            "+" | "-" | "*" => {}
            _ => return binary(op, w, a, b),
        }
        let same = |p: &Operation| p.width == w && p.op == op;
        if let Some(i) = known
            .iter()
            .position(|p| same(p) && p.left == a && p.right == b)
        {
            return format!("rounded{i}");
        }
        if known.len() >= 64 {
            return binary(op, w, a, b);
        }
        if known.is_empty() {
            let names = self
                .float_names
                .iter()
                .filter(|(k, _)| self.input.contains_key(*k));
            let scalars = names.clone().filter(|(k, _)| k.starts_with('p'));
            let cells = names.filter(|(k, _)| k.starts_with("buf"));
            points.cases = examples(scalars.chain(cells));
            self.smt.push_str("; aid: fp pointwise\n");
        }
        let result = format!("rounded{}", known.len());
        writeln!(self.smt, "(declare-const {result} {})", sort(w)).unwrap();
        for (i, p) in known.iter().enumerate().filter(|(_, p)| same(p)) {
            // Require identical input words in order. In particular two
            // numerically equal zeros with opposite signs do not qualify.
            writeln!(
                self.smt,
                "(assert (=> (and (= {a} {}) (= {b} {})) (= {result} rounded{i})))",
                p.left, p.right
            )
            .unwrap();
        }
        writeln!(self.smt, "(assert (= {result} {}))", binary(op, w, a, b)).unwrap();
        known.push(Operation {
            width: w,
            op: op.into(),
            left: a.into(),
            right: b.into(),
        });
        result
    }

    pub(super) fn quotient(&mut self, w: u8, a: &str, b: &str) -> String {
        let name = self.define(w, binary("/", w, a, b));
        self.quotients.insert(name.clone(), (w, a.into(), b.into()));
        name
    }

    pub(super) fn fp_contract_pair(
        &mut self,
        op: &str,
        a: &Symbol,
        b: &Symbol,
        width: u8,
    ) -> String {
        if op == "/" {
            return self.quotient(width, &a.raw, &b.raw);
        }
        // The two divisions must have the same operands in the same order.
        // Source definedness is still checked separately for both operands.
        if matches!(op, "==" | "!=")
            && let Some(pair) = self.quotients.get(&a.raw)
            && self.quotients.get(&b.raw) == Some(pair)
        {
            let x = as_float(&pair.1, pair.0);
            let y = as_float(&pair.2, pair.0);
            let nan = format!(
                "(or (fp.isNaN {x}) (fp.isNaN {y}) (and (fp.isInfinite {x}) (fp.isInfinite {y})) (and (fp.isZero {x}) (fp.isZero {y})))"
            );
            return self.define(
                1,
                if op == "!=" {
                    nan
                } else {
                    format!("(not {nan})")
                },
            );
        }
        let term = self.real_pair(op, a.ty.width, &a.raw, &b.raw);
        if term.starts_with("rounded") {
            // The SSA name already has its own exact defining equation.
            term
        } else {
            self.define(width, term)
        }
    }
}
fn quarter(w: u8) -> String {
    bv(
        if w == 32 {
            0x3e80_0000
        } else {
            0x3fd0_0000_0000_0000
        },
        w,
    )
}
fn quiet_nan(w: u8) -> String {
    bv(
        if w == 32 {
            0x7fc0_0000
        } else {
            0x7ff8_0000_0000_0000
        },
        w,
    )
}
fn as_word(term: String, w: u8) -> String {
    let qnan = quiet_nan(w);
    format!("(let ((r {term})) (ite (fp.isNaN r) {qnan} (fp.to_ieee_bv r)))")
}
pub(super) fn convert(word: &str, w: u8, fp: bool, signed: bool, target: u8) -> String {
    if fp && w == target {
        return word.into();
    }
    let op = if fp || signed {
        "to_fp"
    } else {
        "to_fp_unsigned"
    };
    let input = if fp { as_float(word, w) } else { word.into() };
    as_word(format!("((_ {op} {}) RNE {input})", layout(target)), target)
}
pub(super) fn binary(op: &str, w: u8, a: &str, b: &str) -> String {
    let x = as_float(a, w);
    let y = as_float(b, w);
    match op {
        "==" => format!("(fp.eq {x} {y})"),
        "!=" => format!("(not (fp.eq {x} {y}))"),
        "<" => format!("(fp.lt {x} {y})"),
        "<=" => format!("(fp.leq {x} {y})"),
        ">" => format!("(fp.gt {x} {y})"),
        ">=" => format!("(fp.geq {x} {y})"),
        "+" => as_word(format!("(fp.add RNE {x} {y})"), w),
        "-" => as_word(format!("(fp.sub RNE {x} {y})"), w),
        "*" => as_word(format!("(fp.mul RNE {x} {y})"), w),
        "/" => as_word(format!("(fp.div RNE {x} {y})"), w),
        _ => unreachable!("checked FP operator"),
    }
}
pub(super) fn unary(op: &str, w: u8, word: &str) -> String {
    let x = as_float(word, w);
    match op {
        "-" => as_word(format!("(fp.neg {x})"), w),
        "abs" => as_word(format!("(fp.abs {x})"), w),
        "sqrt" => as_word(format!("(fp.sqrt RNE {x})"), w),
        "is_nan" => format!("(fp.isNaN {x})"),
        "is_inf" => format!("(fp.isInfinite {x})"),
        "is_normal" => format!("(fp.isNormal {x})"),
        "is_subnormal" => format!("(fp.isSubnormal {x})"),
        "is_zero" => format!("(fp.isZero {x})"),
        "is_finite" => format!("(and (not (fp.isNaN {x})) (not (fp.isInfinite {x})))"),
        _ => unreachable!("checked FP operation"),
    }
}

impl<'s> Proof<'_, 's> {
    pub(super) fn fp_contract(
        &mut self,
        at: Token<'s>,
        inner: Id,
        expected: Option<Type>,
        next: usize,
    ) -> Result<Symbol> {
        let target =
            numeric::builtin(at.text).map(|d| Type::scalar(self.program.domains[d].width, Some(d)));
        let hint = if target.is_some() {
            target.filter(|_| matches!(self.program.exprs[inner].kind, Expr::Decimal(_)))
        } else {
            expected.filter(|ty| floating(ty.domain))
        };
        let value = self.contract(inner, hint, next)?;
        let w = value.ty.width;
        let real = floating(value.ty.domain);
        let (ty, term) = if let Some(dest) = target {
            if w == 1 || value.ty.domain.is_some() && !real && !signed(value.ty.domain) {
                return Err(at.error("E71", "floating conversion requires a number"));
            }
            (
                dest,
                convert(&value.raw, w, real, signed(value.ty.domain), dest.width),
            )
        } else {
            if !real {
                return Err(at.error("E71", "floating argument required"));
            }
            let ty = if crate::real::classifier(at.text) {
                bool_ty()
            } else {
                value.ty
            };
            (ty, self.real_unary(at.text, w, &value.raw))
        };
        Ok(Symbol {
            raw: self.define(ty.width, term),
            ty,
            defined: value.defined,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_predicate_matches_ieee_equality_or_two_nans_for_every_pair() {
        for w in [32, 64] {
            let mut query = format!(
                concat!(
                    "(set-logic QF_FPBV)\n(set-option :timeout {})\n",
                    "(declare-const x {})\n(declare-const y {})\n",
                    "(define-fun claim0 () Bool (= {} (or {} (and {} {}))))\n"
                ),
                crate::solver::TIMEOUT_MS,
                sort(w),
                sort(w),
                equal_or_both_nan(w, "x", "y"),
                binary("==", w, "x", "y"),
                unary("is_nan", w, "x"),
                unary("is_nan", w, "y")
            );
            for (i, zero) in [bv(0, w), bv(1u64 << (w - 1), w)].iter().enumerate() {
                let pair = zero_alternatives(w, "x", zero).unwrap();
                assert_eq!(pair, zero_alternatives(w, zero, "x").unwrap());
                writeln!(
                    query,
                    "(define-fun claim{} () Bool (= (or {}) {}))",
                    i + 1,
                    pair.join(" "),
                    binary("==", w, "x", zero)
                )
                .unwrap();
            }
            assert!(
                crate::solver::solve(&query, 3, &["x".into(), "y".into()])
                    .unwrap()
                    .is_none()
            );
        }
    }

    #[test]
    fn unsigned_keys_match_the_four_ordered_ieee_relations() {
        for w in [32, 64] {
            let mut query = format!(
                "(set-logic QF_FPBV)\n(set-option :timeout {})\n(declare-const x {})\n(declare-const y {})\n",
                crate::solver::TIMEOUT_MS,
                sort(w),
                sort(w)
            );
            for (i, op) in ["<", "<=", ">", ">="].iter().enumerate() {
                writeln!(
                    query,
                    "(define-fun claim{i} () Bool (= {} {}))",
                    ordered(op, w, "x", "y"),
                    binary(op, w, "x", "y")
                )
                .unwrap();
            }
            assert!(
                crate::solver::solve(&query, 4, &["x".into(), "y".into()])
                    .unwrap()
                    .is_none()
            );
        }
    }

    #[test]
    fn deferred_obligations_have_the_same_failure_condition() {
        let entry = "(set-logic QF_BV)\n(set-option :timeout 5000)\n(declare-const p (_ BitVec 32))\n(assert (bvult p (_ bv32 32)))\n(check-sat)\n";
        let mut query = entry.to_string();
        for word in ["x", "y", "a", "b"] {
            writeln!(query, "(declare-const {word} Bool)").unwrap();
        }
        query.push_str("(assert x)\n(define-fun claim0 () Bool a)\n(assert y)\n(define-fun claim1 () Bool b)\n");
        scope_premises(&mut query, entry.len(), 2).unwrap();
        assert!(query.starts_with(entry));
        for (i, (new, old)) in [
            ("claim0", "a"),
            ("claim1", "b"),
            ("(and claim0 claim1)", "(and a b)"),
        ]
        .iter()
        .enumerate()
        {
            writeln!(
                query,
                "(define-fun claim{} () Bool (= (not {new}) (and x y (not {old}))))",
                i + 2
            )
            .unwrap();
        }
        assert!(
            crate::solver::diagnose(&query, 2..5, &["p".into()])
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn exponent_classification_includes_subnormals_but_excludes_both_infinities() {
        for w in [32, 64] {
            let query = format!(
                "(set-logic QF_FPBV)\n(set-option :timeout {})\n(declare-const x {})\n(define-fun claim0 () Bool (= {} {}))\n",
                crate::solver::TIMEOUT_MS,
                sort(w),
                finite(w, "x"),
                unary("is_finite", w, "x")
            );
            assert!(
                crate::solver::solve(&query, 1, &["x".into()])
                    .unwrap()
                    .is_none()
            );
        }
    }

    #[test]
    fn bit_predicates_and_partition_hold_for_arbitrary_ieee_inputs() {
        for w in [32, 64] {
            let mut query = format!(
                "(set-logic QF_FPBV)\n(set-option :timeout {})\n",
                crate::solver::TIMEOUT_MS
            );
            for name in ["x", "y"] {
                writeln!(query, "(declare-const {name} {})", sort(w)).unwrap();
            }
            let names = BTreeMap::from([("x".to_string(), w), ("y".to_string(), w)]);
            let split = partition(examples(names.iter()), names.iter()).unwrap();
            let tautology = split
                .strip_prefix("(assert ")
                .unwrap()
                .strip_suffix(')')
                .unwrap();
            writeln!(query, "(define-fun claim0 () Bool {tautology})").unwrap();
            writeln!(
                query,
                "(define-fun claim1 () Bool (= {} {}))",
                nan(w, "x"),
                unary("is_nan", w, "x")
            )
            .unwrap();
            writeln!(
                query,
                "(define-fun claim2 () Bool (= {} {}))",
                equality(w, "x", "y"),
                binary("==", w, "x", "y")
            )
            .unwrap();
            assert!(
                crate::solver::solve(&query, 3, &["x".into(), "y".into()])
                    .unwrap()
                    .is_none()
            );
            // A witness outside all preferred assignments must still be found.
            writeln!(query, "{split}\n; aid: fp pointwise").unwrap();
            writeln!(
                query,
                "(define-fun claim3 () Bool (not (and (= x {}) (= y {}))))",
                bv(1, w),
                bv(3, w)
            )
            .unwrap();
            let (claim, model) = crate::solver::solve(&query, 4, &["x".into(), "y".into()])
                .unwrap()
                .unwrap();
            assert_eq!((claim, model["x"], model["y"]), (3, 1, 3));
        }
    }
}
