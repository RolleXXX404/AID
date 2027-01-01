//! Fixed-width numeric scalars, distinct from user-declared enum domains.
//! The checker orders signed bit patterns by flipping the sign bit. Literal
//! and LLVM values stay in their ordinary two's-complement representation.

use crate::Result;
use crate::ast::{Domain, Id, Interval, Type, mask};
use crate::lexer::Token;
use std::collections::BTreeMap;

pub const I32: usize = 0;
pub const I64: usize = 1;
pub const F32: usize = 2;
pub const F64: usize = 3;

pub fn builtin(name: &str) -> Option<usize> {
    match name {
        "int" | "i32" => Some(I32),
        "long" | "i64" => Some(I64),
        "float" | "f32" => Some(F32),
        "double" | "f64" => Some(F64),
        _ => None,
    }
}

pub fn signed(domain: Option<usize>) -> bool {
    matches!(domain, Some(I32 | I64))
}

impl Interval {
    /// Bounds in the order used by the source checker. Addition is wide
    /// enough for either extreme, including i64::MIN and u64::MAX.
    pub fn ordered(self, w: u8, domain: Option<usize>) -> Option<(u64, u64)> {
        if !matches!(w, 32 | 64) || (domain.is_some() && !signed(domain)) {
            return None;
        }
        let bias = if signed(domain) {
            i128::from(sign(w))
        } else {
            0
        };
        let a = self.first + bias;
        let b = self.last + bias;
        (0 <= a && a <= b && b <= i128::from(mask(w))).then_some((a as u64, b as u64))
    }
}
pub fn floating(domain: Option<usize>) -> bool {
    matches!(domain, Some(F32 | F64))
}

pub fn llvm_type(width: u8, fp: bool) -> &'static str {
    match (width, fp) {
        (1, false) => "i1",
        (32, false) => "i32",
        (64, false) => "i64",
        (32, true) => "float",
        (64, true) => "double",
        _ => unreachable!("checked scalar width"),
    }
}

pub fn definitions<'s>() -> Vec<Domain<'s>> {
    [("i32", 32), ("i64", 64), ("f32", 32), ("f64", 64)]
        .into_iter()
        .map(|(name, width)| Domain {
            at: Token {
                text: name,
                line: 1,
                column: 1,
            },
            name,
            width,
            address: false,
            value: None,
            variants: Default::default(),
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Number {
    #[default]
    Plain,
    Signed,
    Float,
}

pub struct Widths {
    numbers: Vec<(u8, Number)>,
    mutable: BTreeMap<Id, Type>,
    pub(crate) heads: BTreeMap<Id, BTreeMap<String, Type>>,
}

impl Widths {
    pub fn new(len: usize) -> Self {
        Self {
            numbers: vec![Default::default(); len],
            mutable: BTreeMap::new(),
            heads: BTreeMap::new(),
        }
    }

    // Keep the nominal domain only for locals that can cross a backedge.
    pub fn bind_mutable(&mut self, id: Id, ty: Type) {
        self.mutable.insert(id, ty);
    }

    pub fn mutable_type(&self, id: Id) -> Type {
        self.mutable[&id]
    }

    pub fn record(&mut self, id: Id, width: u8, domain: Option<usize>) {
        self.numbers[id] = (
            width,
            if signed(domain) {
                Number::Signed
            } else if floating(domain) {
                Number::Float
            } else {
                Number::Plain
            },
        );
    }

    pub fn signed(&self, id: Id) -> bool {
        self.numbers[id].1 == Number::Signed
    }

    pub fn fp(&self, id: Id) -> bool {
        self.numbers[id].1 == Number::Float
    }

    pub fn llvm(&self, id: Id) -> &'static str {
        llvm_type(self[id], self.fp(id))
    }
}

impl std::ops::Index<Id> for Widths {
    type Output = u8;
    fn index(&self, id: Id) -> &u8 {
        &self.numbers[id].0
    }
}

pub fn sign(w: u8) -> u64 {
    1 << (w - 1)
}

pub fn value(bits: u64, w: u8) -> i128 {
    i128::from(bits ^ sign(w)) - i128::from(sign(w))
}

pub fn literal(at: Token<'_>, k: u64, w: u8) -> Option<u64> {
    if at.text == "-" {
        (k <= sign(w)).then(|| k.wrapping_neg() & mask(w))
    } else {
        (k < sign(w)).then_some(k)
    }
}

pub fn constant(at: Token<'_>, a: u64, b: u64, width: u8) -> Result<u64> {
    let (x, y) = (value(a, width), value(b, width));
    let min = -i128::from(sign(width));
    let max = -min - 1;
    let overflow = || at.error("E16", "signed constant overflow");
    let n = match at.text {
        "+" | "+%" => x + y,
        "-" | "-%" => x - y,
        "*" | "*%" => x * y,
        "/" | "%" if y == 0 => return Err(at.error("E17", "zero divisor in constant expression")),
        "/" | "%" if x == min && y == -1 => return Err(overflow()),
        "/" => x / y,
        "%" => x % y,
        "<<" | ">>" if !(0..i128::from(width)).contains(&y) => {
            return Err(at.error("E15", "invalid shift"));
        }
        "<<" => x << y,
        ">>" => x >> y,
        "|" => x | y,
        "&" => x & y,
        "^" => x ^ y,
        _ => return Err(at.error("E53", "expected a closed signed expression")),
    };
    if !matches!(at.text, "+%" | "-%" | "*%" | "<<") && !(min..=max).contains(&n) {
        return Err(overflow());
    }
    Ok(n as u64 & mask(width))
}
