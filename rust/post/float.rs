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

fn nan(w: u8, x: &str) -> String {
    let infinity = if w == 32 {
        0x7f80_0000
    } else {
        0x7ff0_0000_0000_0000
    };
    format!("(bvugt {} {})", magnitude(w, x), bv(infinity, w))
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
    // Cover every remaining input, even when all earlier cases are infeasible.
    let p = cases.join(" ");
    (!p.is_empty()).then(|| format!("(assert (or {p} (not (or {p}))))"))
}

impl Proof<'_, '_> {
    fn alternating(&self) -> Option<String> {
        if !self.input.contains_key("ordinal") || self.points.as_ref()?.addresses.is_empty() {
            return None;
        }
        // Bias one witness towards neighbouring cells of different magnitude.
        // 2**precision and 1/4 are exactly representable. Address parity
        // ensures consistency between reads, including symbolic aliases.
        let mut terms = Vec::new();
        let names = self.float_names.iter().filter(|(k, _)| {
            self.input.contains_key(*k) && (k.starts_with("buf") || k.starts_with('p'))
        });
        for (key, &w) in names.take(32) {
            let small = bv(
                if w == 32 {
                    0x3e80_0000
                } else {
                    0x3fd0_0000_0000_0000
                },
                w,
            );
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

    pub(super) fn finish_points(&mut self) {
        let alternating = self.alternating();
        let Some(points) = &mut self.points else {
            return;
        };
        if points.operations.is_empty() {
            return;
        }
        if let Some(case) = alternating {
            points.cases.insert(0, case);
        }
        let cells = self.float_names.iter().filter(|(k, _)| {
            self.input.contains_key(*k) && (k.starts_with("buf") || k.starts_with("cbuf"))
        });
        if let Some(assertion) = partition(std::mem::take(&mut points.cases), cells) {
            writeln!(self.smt, "{assertion}").unwrap();
        }
    }

    pub(super) fn real_unary(&self, op: &str, w: u8, x: &str) -> String {
        if self.points.is_some() && op == "is_nan" {
            nan(w, x)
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
