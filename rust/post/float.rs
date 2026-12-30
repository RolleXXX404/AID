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

impl Proof<'_, '_> {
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
        self.define(width, binary(op, a.ty.width, &a.raw, &b.raw))
    }
}
fn as_word(term: String, w: u8) -> String {
    let qnan = bv(
        if w == 32 {
            0x7fc0_0000
        } else {
            0x7ff8_0000_0000_0000
        },
        w,
    );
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
            (ty, unary(at.text, w, &value.raw))
        };
        Ok(Symbol {
            raw: self.define(ty.width, term),
            ty,
            defined: value.defined,
        })
    }
}
