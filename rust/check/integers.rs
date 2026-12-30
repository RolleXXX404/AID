//! Signed ranges occupy the same state space as unsigned ones. The endpoints
//! have their order bit flipped. Use i128 for the mathematical intermediate,
//! including the product of two minimum i64 values.

use super::{Range, comparison};
use crate::Result;
use crate::lexer::Token;
use crate::numeric::sign;

pub(super) const ZERO: u8 = 1;
pub(super) const MINUS_ONE: u8 = 2;

impl Range {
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
