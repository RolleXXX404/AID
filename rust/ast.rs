//! Expressions live in a flat arena so even long operator chains drop iteratively.
use crate::lexer::Token;

pub type Id = usize;
pub type Block<'s> = Vec<Statement<'s>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Int,
    View,
    Signal,
    Slot,
    Receipt,
}

#[derive(Clone, Copy, Debug)]
pub struct Type {
    pub kind: Kind,
    pub width: u8,
    pub count: u8,
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub offset: u8,
    pub length: u8,
}

pub fn mask(bits: u8) -> u64 {
    u64::MAX >> (64 - bits)
}

pub struct Expression<'s> {
    pub at: Token<'s>,
    pub kind: Expr<'s>,
}

pub enum Expr<'s> {
    Literal(u64),
    Name,
    Acquire(Token<'s>),
    Index(Id),
    Bits {
        base: Id,
        offset: u64,
        length: u64,
        width: Option<u8>,
    },
    Pack {
        width: u8,
        values: Vec<(Field, Id)>,
    },
    Binary(Id, Id),
}

pub struct Statement<'s> {
    pub at: Token<'s>,
    pub kind: Stmt<'s>,
}

pub enum Stmt<'s> {
    Let {
        name: Token<'s>,
        width: Option<u8>,
        value: Id,
    },
    Checked {
        name: Token<'s>,
        width: Option<u8>,
        left: Id,
        right: Id,
        failure: Block<'s>,
    },
    Guard(Id, Block<'s>),
    If(Id, Block<'s>, Block<'s>),
    Stage {
        slot: Token<'s>,
        index: u64,
        value: Id,
    },
    Return(Id),
    Finish {
        actions: Vec<(Token<'s>, Token<'s>)>,
        result: Id,
    },
}

pub struct Effect<'s> {
    pub at: Token<'s>,
    pub name: Token<'s>,
    pub success: Option<u64>,
}

pub struct Procedure<'s> {
    pub name: Token<'s>,
    pub params: Vec<(Token<'s>, Type)>,
    pub result: u8,
    pub effects: Vec<Effect<'s>>,
    pub order: Option<Vec<Token<'s>>>,
    pub body: Block<'s>,
}

pub struct Program<'s> {
    pub exprs: Vec<Expression<'s>>,
    pub procs: Vec<Procedure<'s>>,
}
