//! Signed ranges occupy the same state space as unsigned ones. The endpoints
//! have their order bit flipped. Use i128 for the mathematical intermediate,
//! including the product of two minimum i64 values.

use super::{Range, comparison};
use crate::Result;
use crate::lexer::Token;
use crate::numeric::{sign, signed};

pub(super) const ZERO: u8 = 1;
pub(super) const MINUS_ONE: u8 = 2;

impl Range {
    pub(super) fn convert(
        self,
        at: Token<'_>,
        dest: crate::ast::Type,
        checked: bool,
        source: &crate::ast::Expression<'_>,
    ) -> Result<Self> {
        use crate::ast::Expr;
        use crate::casts;
        if !casts::valid_source(self.w, self.domain) {
            return Err(at.error("E19", "conversion requires a numeric source"));
        }
        let out = Self {
            domain: dest.domain,
            ..Self::full(dest.width)
        };
        let invalid = || at.error("E16", "use fit with an explicit failure branch");
        let (lo, hi) = if crate::numeric::floating(self.domain) {
            if checked {
                return Ok(out);
            }
            let bits = match source.kind {
                Expr::Constant(bits, _) => bits,
                Expr::Decimal(digits) => {
                    crate::real::literal(digits, source.at.text == "-", self.w)
                        .ok_or_else(invalid)?
                }
                _ => return Err(invalid()),
            };
            let n = casts::exact_float_int(bits, self.w, dest).ok_or_else(invalid)?;
            (n, n)
        } else if signed(self.domain) {
            self.ends()
        } else {
            (i128::from(self.lo), i128::from(self.hi))
        };
        let (min, max) = casts::limits(dest.width, signed(dest.domain));
        if !checked && (lo < min || hi > max) {
            return Err(invalid());
        }
        if hi < min || lo > max {
            return Ok(out);
        }
        Ok(Self {
            lo: (lo.max(min) - min) as u64,
            hi: (hi.min(max) - min) as u64,
            ..out
        })
    }

    pub(super) fn ordered_sub(
        self,
        at: Token<'_>,
        rhs: Self,
        equal: bool,
        strict: bool,
    ) -> Result<Self> {
        if self.w == 1 {
            return Err(at.error("E12", "integer operand required"));
        }
        let zero = if signed(self.domain) { sign(self.w) } else { 0 };
        let (lo, hi) = if equal {
            (zero, zero)
        } else {
            let maximum = self
                .hi
                .checked_sub(rhs.lo)
                .and_then(|v| v.checked_add(zero))
                .ok_or_else(|| at.error("E16", "ordered difference exceeds the result type"))?;
            (
                zero + self.lo.saturating_sub(rhs.hi).max(u64::from(strict)),
                maximum,
            )
        };
        if hi > crate::ast::mask(self.w) || lo > hi {
            return Err(at.error("E16", "ordered difference exceeds the result type"));
        }
        Ok(Self {
            lo,
            hi,
            ..self.signed_full()
        })
    }

    pub(super) fn checked_interval(self, op: &str, rhs: Self) -> Self {
        let full = self.signed_full();
        if signed(self.domain) {
            let (a, b) = self.ends();
            let (c, d) = rhs.ends();
            let (low, high) = match op {
                "add_checked" => (a + c, b + d),
                "sub_checked" => (a - d, b - c),
                "mul_checked" => {
                    let p = [a * c, b * c, a * d, b * d];
                    (*p.iter().min().unwrap(), *p.iter().max().unwrap())
                }
                _ => unreachable!("checked integer operation"),
            };
            let (min, max) = full.ends();
            if high < min || low > max {
                return full;
            }
            return Self {
                lo: (low.max(min) - min) as u64,
                hi: (high.min(max) - min) as u64,
                ..full
            };
        }
        let (low, high) = match op {
            "add_checked" => (self.lo.checked_add(rhs.lo), self.hi.saturating_add(rhs.hi)),
            "sub_checked" if self.hi < rhs.lo => return full,
            "sub_checked" => (Some(self.lo.saturating_sub(rhs.hi)), self.hi - rhs.lo),
            "mul_checked" => (self.lo.checked_mul(rhs.lo), self.hi.saturating_mul(rhs.hi)),
            _ => unreachable!("checked integer operation"),
        };
        match low {
            Some(lo) if lo <= full.hi => Self {
                lo,
                hi: high.min(full.hi),
                ..full
            },
            _ => full,
        }
    }
    pub(super) fn signed_full(self) -> Self {
        Self {
            domain: self.domain,
            ..Self::full(self.w)
        }
    }

    fn ends(self) -> (i128, i128) {
        let bias = i128::from(sign(self.w));
        (i128::from(self.lo) - bias, i128::from(self.hi) - bias)
    }

    fn signed_bounds(self, at: Token<'_>, lo: i128, hi: i128) -> Result<Self> {
        let bias = i128::from(sign(self.w));
        if lo < -bias || hi >= bias {
            return Err(at.error(
                "E16",
                format!("signed result {lo}..{hi} is outside i{}", self.w),
            ));
        }
        Ok(Self {
            lo: (lo + bias) as u64,
            hi: (hi + bias) as u64,
            ..self.signed_full()
        })
    }

    pub(super) fn negate(self, at: Token<'_>) -> Result<Self> {
        let (lo, hi) = self.ends();
        self.signed_bounds(at, -hi, -lo)
    }

    pub(super) fn signed_div(self, at: Token<'_>, divisor: Self, checked: bool) -> Result<Self> {
        let (min, max) = self.signed_full().ends();
        let (a, b) = self.ends();
        let (c, d) = divisor.ends();
        let includes = |k| c <= k && k <= d;
        if !checked {
            if includes(0) && divisor.excluded & ZERO == 0 {
                return Err(at.error("E17", "signed divisor may be zero"));
            }
            if a == min && includes(-1) && divisor.excluded & MINUS_ONE == 0 {
                return Err(at.error("E16", "signed minimum divided by -1"));
            }
        }
        let negative = if divisor.excluded & MINUS_ONE != 0 {
            -2
        } else {
            -1
        };
        let mut low = i128::MAX;
        let mut high = i128::MIN;
        let mut magnitude = 0;
        let mut smallest = 0;
        let mut biggest = 0;
        for (start, end) in [(c, d.min(negative)), (c.max(1), d)] {
            if start > end {
                continue;
            }
            for y in [start, end] {
                magnitude = magnitude.max(y.abs());
                if smallest == 0 || y < smallest {
                    smallest = y;
                }
                if biggest == 0 || y > biggest {
                    biggest = y;
                }
                let u = (a / y).min(max);
                let v = (b / y).min(max);
                low = low.min(u).min(v);
                high = high.max(u).max(v);
            }
        }
        if magnitude == 0 {
            return Ok(self.signed_full());
        }
        if matches!(at.text, "%" | "rem_checked") {
            if a == b && smallest == biggest && !(a == min && smallest == -1) {
                let r = a % smallest;
                return self.signed_bounds(at, r, r);
            }
            low = a.min(0).max(1 - magnitude);
            high = b.max(0).min(magnitude - 1);
        }
        self.signed_bounds(at, low, high)
    }

    pub(super) fn signed_binary(self, at: Token<'_>, rhs: Self) -> Result<Self> {
        let (a, b) = self.ends();
        let (c, d) = rhs.ends();
        let (lo, hi) = match at.text {
            "+" => (a + c, b + d),
            "-" => (a - d, b - c),
            "*" => {
                let products = [a * c, b * c, a * d, b * d];
                (
                    *products.iter().min().unwrap(),
                    *products.iter().max().unwrap(),
                )
            }
            "/" | "%" => return self.signed_div(at, rhs, false),
            "<<" | ">>" if c < 0 || d >= i128::from(self.w) => {
                return Err(at.error("E15", "invalid signed shift count"));
            }
            ">>" => (
                a >> if a >= 0 { d } else { c },
                b >> if b >= 0 { c } else { d },
            ),
            "&" if a >= 0 && c >= 0 => (0, b.min(d)),
            "&" if a >= 0 => (0, b),
            "&" if c >= 0 => (0, d),
            "&" | "|" | "^" | "<<" | "+%" | "-%" | "*%" => return Ok(self.signed_full()),
            op if comparison(op) => return Ok(Self::full(1)),
            _ => return Err(at.error("E12", "unsupported signed operator")),
        };
        self.signed_bounds(at, lo, hi)
    }
}
