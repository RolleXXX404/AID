//! Binary32/64 literals and compile-time arithmetic for the explicit FP profile.
//! Parse directly into the requested width. A binary32 literal never passes
//! through a rounded binary64 intermediate.

use crate::Result;
use crate::lexer::Token;

pub fn decimal(text: &str) -> bool {
    !text.starts_with("0x") && text.contains(['.', 'e', 'E'])
}

pub fn classifier(name: &str) -> bool {
    matches!(
        name,
        "is_nan" | "is_inf" | "is_finite" | "is_zero" | "is_normal" | "is_subnormal"
    )
}

pub fn unary(name: &str) -> bool {
    classifier(name) || matches!(name, "abs" | "sqrt" | "float" | "double" | "f32" | "f64")
}

pub fn integer(value: u64, negative: bool, w: u8) -> Option<u64> {
    let digits = if w == 32 { 24 } else { 53 };
    if value != 0 && 64 - value.leading_zeros() - value.trailing_zeros() > digits {
        return None;
    }
    let sign = u64::from(negative) << (w - 1);
    let bits = if w == 32 {
        u64::from((value as f32).to_bits())
    } else {
        (value as f64).to_bits()
    };
    Some(bits | sign)
}

pub fn literal(text: &str, negative: bool, w: u8) -> Option<u64> {
    let digits = text.replace('_', "");
    if digits.len() > 128 {
        return None;
    }
    let mantissa = if let Some((m, e)) = digits.split_once(['e', 'E']) {
        if e.parse::<i32>().ok()?.unsigned_abs() > 4096 {
            return None;
        }
        m
    } else {
        digits.as_str()
    };
    let exact_zero = mantissa.bytes().all(|b| matches!(b, b'0' | b'.'));
    let sign = u64::from(negative) << (w - 1);
    if w == 32 {
        let v = digits.parse::<f32>().ok()?;
        (v.is_finite() && (v != 0.0 || exact_zero)).then(|| u64::from(v.to_bits()) | sign)
    } else {
        let v = digits.parse::<f64>().ok()?;
        (v.is_finite() && (v != 0.0 || exact_zero)).then(|| v.to_bits() | sign)
    }
}

pub fn constant(at: Token<'_>, left: u64, right: Option<u64>, w: u8) -> Result<u64> {
    macro_rules! evaluate {
        ($float:ty,$bits:ty) => {{
            let x = <$float>::from_bits(left as $bits);
            let y = <$float>::from_bits(right.unwrap_or(0) as $bits);
            let v = match at.text {
                "-" if right.is_none() => -x,
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => x / y,
                _ => return Err(at.error("E53", "unsupported FP constant expression")),
            };
            if !v.is_finite() {
                return Err(at.error("E18", "a named floating constant must be finite"));
            }
            v.to_bits() as u64
        }};
    }
    Ok(if w == 32 {
        evaluate!(f32, u32)
    } else {
        evaluate!(f64, u64)
    })
}
