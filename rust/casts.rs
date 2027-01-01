//! Conversions into fixed-width integer words. Keep the mathematical
//! definedness test independent of the representable comparisons used in IR.

use crate::Result;
use crate::ast::Type;
use crate::lexer::Token;
use crate::numeric::{self, floating, signed};

pub fn destination(name: &str) -> Option<Type> {
    match name {
        "int" | "i32" => Some(Type::scalar(32, Some(numeric::I32))),
        "long" | "i64" => Some(Type::scalar(64, Some(numeric::I64))),
        "u32" => Some(Type::scalar(32, None)),
        "u64" => Some(Type::scalar(64, None)),
        _ => None,
    }
}

pub fn predicate(name: &str) -> Option<Type> {
    let key = name.strip_prefix("fits_")?;
    if matches!(key, "i32" | "i64" | "u32" | "u64") {
        destination(key)
    } else {
        None
    }
}

pub fn valid_source(w: u8, d: Option<usize>) -> bool {
    matches!(w, 32 | 64) && (d.is_none() || signed(d) || floating(d))
}

pub fn type_check(at: Token<'_>, annotation: Option<Type>) -> Result<Type> {
    annotation
        .filter(|t| t.width != 1 && (t.domain.is_none() || signed(t.domain)))
        .ok_or_else(|| at.error("E19", "fit needs an explicit integer result type"))
}

pub fn limits(w: u8, s: bool) -> (i128, i128) {
    let bound = 1_i128 << (w - u8::from(s));
    (if s { -bound } else { 0 }, bound - 1)
}

pub fn exact_float_int(raw: u64, w: u8, dest: Type) -> Option<i128> {
    let x = if w == 32 {
        f64::from(f32::from_bits(raw as u32))
    } else {
        f64::from_bits(raw)
    };
    let (a, b) = limits(dest.width, signed(dest.domain));
    let n = x.trunc();
    (n >= a as f64 && n < (b + 1) as f64).then_some(n as i128)
}

fn float_bits(n: i128, w: u8) -> u64 {
    if w == 32 {
        u64::from((n as f32).to_bits())
    } else {
        (n as f64).to_bits()
    }
}

pub fn tests(value: &str, w: u8, fp: bool, sign: bool, dest: Type) -> Vec<String> {
    let (min, max) = limits(dest.width, signed(dest.domain));
    let ty = numeric::llvm_type(w, fp);
    if fp {
        let c = |n: i128| format!("bitcast (i{w} {} to {ty})", float_bits(n, w));
        // Only binary64 can distinguish -2147483649 from -2147483648.
        // For unsigned destinations -1 is always an exact open boundary.
        let (relation, below) = if min == 0 || w == 64 && dest.width == 32 {
            ("ogt", min - 1)
        } else {
            ("oge", min)
        };
        return vec![
            format!("fcmp {relation} {ty} {value}, {}", c(below)),
            format!("fcmp olt {ty} {value}, {}", c(max + 1)),
        ];
    }
    let mut tests = Vec::new();
    let (first, last) = limits(w, sign);
    if min > first {
        tests.push(format!("icmp sge {ty} {value}, {min}"));
    }
    if max < last {
        let pred = if sign { "sle" } else { "ule" };
        tests.push(format!("icmp {pred} {ty} {value}, {max}"));
    }
    tests
}

pub fn instruction(value: &str, w: u8, fp: bool, sign: bool, dest: Type) -> Option<String> {
    let op = if fp {
        if signed(dest.domain) {
            "fptosi"
        } else {
            "fptoui"
        }
    } else if w == dest.width {
        return None;
    } else if w > dest.width {
        "trunc"
    } else if sign {
        "sext"
    } else {
        "zext"
    };
    Some(format!(
        "{op} {} {value} to i{}",
        numeric::llvm_type(w, fp),
        dest.width
    ))
}

pub fn terms(value: &str, w: u8, fp: bool, sign: bool, dest: Type) -> (String, String) {
    let n = dest.width;
    let (min, max) = limits(n, signed(dest.domain));
    if fp {
        let layout = if w == 32 { "8 24" } else { "11 53" };
        let as_fp = |arg: &str| format!("((_ to_fp {layout}) {arg})");
        let bound = |k: i128| as_fp(&format!("(_ bv{} {w})", float_bits(k, w)));
        let v = as_fp(value);
        let test = format!(
            "(let ((t (fp.roundToIntegral RTZ {v}))) (and (fp.geq t {}) (fp.lt t {})))",
            bound(min),
            bound(max + 1)
        );
        let to = if signed(dest.domain) {
            "fp.to_sbv"
        } else {
            "fp.to_ubv"
        };
        return (test, format!("((_ {to} {n}) RTZ {v})"));
    }
    let op = if sign { "sign_extend" } else { "zero_extend" };
    let full = format!("((_ {op} {}) {value})", 65 - w);
    let lo = min.rem_euclid(1_i128 << 65);
    let test = format!("(and (bvsle (_ bv{lo} 65) {full}) (bvsle {full} (_ bv{max} 65)))");
    (test, format!("((_ extract {} 0) {full})", n - 1))
}
