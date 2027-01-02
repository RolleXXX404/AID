//! Expressions live in a flat arena so even long operator chains drop iteratively.
use crate::lexer::Token;
use std::collections::BTreeMap;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Type {
    pub mode: Mode,
    pub kind: Kind,
    pub width: u8,
    pub count: u32,
    pub domain: Option<usize>,
    pub record: Option<usize>,
    pub block: bool,
    pub buffer: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Plain,
    Own,
    Loan,
    Edit,
}

impl Type {
    pub fn unsigned(self) -> bool {
        self.domain.is_none() && matches!(self.width, 32 | 64)
    }

    pub fn writable(self) -> bool {
        self.kind == Kind::View && matches!(self.mode, Mode::Own | Mode::Edit)
    }

    pub fn scalar(width: u8, domain: Option<usize>) -> Self {
        Self {
            kind: Kind::Int,
            mode: Mode::Plain,
            width,
            count: 1,
            domain,
            record: None,
            block: false,
            buffer: false,
        }
    }

    pub fn element(self, records: &[Record<'_>], index: u64) -> Self {
        self.record.map_or(self, |r| {
            let fields = &records[r].fields;
            let n = index as usize;
            fields[if self.block { n % fields.len() } else { n }].ty
        })
    }

    pub fn cells(self, records: &[Record<'_>]) -> u64 {
        let fields = if self.block {
            records[self.record.expect("record block")].fields.len() as u64
        } else {
            1
        };
        u64::from(self.count) * fields
    }

    pub fn cell_label(self, records: &[Record<'_>], name: &str, index: usize) -> String {
        if let Some(layout) = self.record {
            let fields = &records[layout].fields;
            if self.block {
                format!(
                    "{name}[{}].{}",
                    index / fields.len(),
                    fields[index % fields.len()].name
                )
            } else {
                format!("{name}.{}", fields[index].name)
            }
        } else {
            format!("{name}[{index}]")
        }
    }
}

#[derive(Clone, Copy)]
pub struct ValueClass<'s> {
    pub member: &'s str,
    pub low: u64,
    pub high: u64,
}

pub struct Domain<'s> {
    pub value: Option<ValueClass<'s>>,
    pub address: bool,
    pub at: Token<'s>,
    pub name: &'s str,
    pub width: u8,
    pub variants: BTreeMap<&'s str, u64>,
}

pub struct Member<'s> {
    pub name: &'s str,
    pub ty: Type,
    pub offset: usize,
}

pub struct Record<'s> {
    pub at: Token<'s>,
    pub fields: Vec<Member<'s>>,
    pub word_width: u8,
    pub alignment: u8,
    pub bytes: usize,
    pub padding: Vec<usize>,
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub offset: u8,
    pub length: u8,
}

pub fn mask(bits: u8) -> u64 {
    u64::MAX >> (64 - bits)
}

#[derive(Clone, Copy)]
pub struct IndexUse<'s> {
    pub name: &'s str,
    /// Original counter value in this proof copy, before any displacement.
    pub origin: u64,
}

pub struct Expression<'s> {
    pub at: Token<'s>,
    pub kind: Expr<'s>,
    pub induction: Option<IndexUse<'s>>,
}

/// A control expression can branch without first producing a boolean phi.
/// Other uses retain the ordinary lazy selection and its scalar result.
pub fn logical_test(nodes: &[Expression<'_>], mut id: Id) -> bool {
    while let Expr::Not(inner) = nodes[id].kind {
        id = inner;
    }
    matches!(nodes[id].kind, Expr::Select(..))
        && matches!(nodes[id].at.text, "&&" | "||")
        && single_flag(nodes, id).is_none()
}

/// One reference to an existing scalar can serve for both operands.
/// A name is still checked as bool. Calls and memory reads are never names.
pub fn single_flag(nodes: &[Expression<'_>], id: Id) -> Option<Id> {
    let node = &nodes[id];
    let Expr::Select(left, yes, no) = node.kind else {
        return None;
    };
    let (right, neutral) = match node.at.text {
        "&&" => (yes, 1),
        "||" => (no, 0),
        _ => return None,
    };
    match (&nodes[left].kind, &nodes[right].kind) {
        (Expr::Name, Expr::Name) if nodes[left].at.text == nodes[right].at.text => Some(left),
        (Expr::Name, Expr::Constant(v, ty)) if ty.width == 1 && *v == neutral => Some(left),
        (Expr::Constant(v, ty), Expr::Name) if ty.width == 1 && *v == neutral => Some(right),
        _ => None,
    }
}

pub struct Binding<'s> {
    pub name: Token<'s>,
    pub hint: Option<Type>,
    pub subject: Id,
}

/// One evaluation and two mathematical endpoints. The inclusive end is
/// computed before fitting either endpoint to the operand's word width.
#[derive(Clone, Copy)]
pub struct Interval {
    pub value: Id,
    pub first: i128,
    pub last: i128,
    pub negative: bool,
}

pub enum Expr<'s> {
    Prefix(Box<Prefix<'s>>),
    Reference(Token<'s>, bool, Option<Id>),
    Old(Id),
    Choice(Option<Box<Binding<'s>>>, Id),
    Select(Id, Id, Id),
    Either(Id, Id),
    Interval(Box<Interval>),
    Is(Id, usize, bool),
    Wrap(Id, usize),
    Unbox(Id),
    Call(Vec<Id>),
    Literal(u64),
    Decimal(&'s str),
    Floating(Id),
    Convert(Id, Type),
    Fits(Id, Type),
    Constant(u64, Type),
    Code(Id),
    Member(u64),
    RowField(Id, u64),
    Outcome(Token<'s>),
    Not(Id),
    Neg(Id),
    Name,
    Acquire(Token<'s>),
    History(Token<'s>, Option<Id>),
    Before(Box<[(Token<'s>, Id); 2]>),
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

pub struct Prefix<'s> {
    pub binder: Token<'s>,
    pub bound: Id,
    pub maximum: u32,
    pub predicate: Id,
}

pub struct Attempt<'s> {
    pub body: Block<'s>,
    pub test: Token<'s>,
    pub condition: Id,
}

#[derive(Clone, Copy)]
pub struct Induction<'s> {
    pub index: Token<'s>,
    pub start: u64,
    pub dynamic: bool,
    pub expandable_only: bool,
}

pub struct Slice<'s> {
    pub source: Token<'s>,
    pub name: Token<'s>,
    pub offset: Id,
    pub failure: Option<Block<'s>>,
}

#[derive(Clone, Copy)]
pub enum StoreIndex<'s> {
    Fixed(Option<IndexUse<'s>>),
    BufferRow(Id),
}

pub struct LoopContract<'s> {
    pub bound: Option<Token<'s>>,
    pub clauses: Vec<Id>,
}

pub enum Stmt<'s> {
    Walk {
        index: Token<'s>,
        count: u32,
        body: Block<'s>,
        contract: Option<Box<LoopContract<'s>>>,
    },
    Slice(Box<Slice<'s>>),
    Move(Token<'s>, Token<'s>),
    Drop(Token<'s>),
    Store(Token<'s>, u64, Id, StoreIndex<'s>),
    Let {
        mutable: bool,
        name: Token<'s>,
        annotation: Option<Type>,
        value: Id,
    },
    Assign(Token<'s>, Id),
    Fit {
        name: Token<'s>,
        dest: Type,
        source: Id,
        failure: Block<'s>,
    },
    Scope {
        borrow: Option<Box<(Token<'s>, Token<'s>)>>,
        index: Option<Induction<'s>>,
        body: Block<'s>,
        discard: bool,
    },
    Limit(Token<'s>, u64),
    Retry {
        attempts: Vec<Attempt<'s>>,
        staged: bool,
        exhausted: Token<'s>,
        failure: Block<'s>,
    },
    Checked {
        name: Token<'s>,
        annotation: Option<Type>,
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
    /// One bit per declared member of a single record. None covers the whole object.
    pub fields: Option<u64>,
}

pub struct Projection {
    pub first: usize,
    pub offset: usize,
    pub mode: Mode,
}

pub struct Procedure<'s> {
    pub projections: BTreeMap<usize, Projection>,
    pub aliases: BTreeMap<&'s str, &'s str>,
    pub slices: BTreeMap<&'s str, (&'s str, Type)>,
    pub internal: bool,
    pub effectful: bool,
    pub contract_reads: bool,
    pub requires: Vec<Id>,
    pub name: Token<'s>,
    pub params: Vec<(Token<'s>, Type)>,
    pub result: u8,
    pub returns: Option<usize>,
    pub ensures: Vec<Id>,
    pub families: BTreeMap<usize, (&'s str, u64)>,
    pub loop_labels: BTreeMap<&'s str, Token<'s>>,
    pub effects: Vec<Effect<'s>>,
    pub fp: bool,
    pub compute: bool,
    pub order: Option<Vec<Token<'s>>>,
    pub body: Block<'s>,
}

impl<'s> Procedure<'s> {
    pub fn write_fields(&self, name: &str) -> Option<u64> {
        self.effects
            .iter()
            .find(|e| e.name.text == name && e.at.text == "write")
            .and_then(|e| e.fields)
    }

    pub fn root(&self, name: &'s str) -> &'s str {
        self.aliases.get(name).copied().unwrap_or(name)
    }
}

pub struct Program<'s> {
    pub exprs: Vec<Expression<'s>>,
    pub procs: Vec<Procedure<'s>>,
    pub domains: Vec<Domain<'s>>,
    pub records: Vec<Record<'s>>,
}
