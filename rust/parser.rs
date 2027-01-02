mod choices;
mod contracts;
mod declarations;
mod iterations;
mod statements;
mod workspaces;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::lexer::{Lexer, Token};
use crate::numeric;
use crate::{MAX_DEPTH, Result};

fn precedence(op: &str) -> u8 {
    match op {
        "=>" => 1,
        "||" => 2,
        "&&" => 3,
        "==" | "!=" | "<" | ">" | "<=" | ">=" => 4,
        "|" => 5,
        "^" => 6,
        "&" => 7,
        "<<" | ">>" => 8,
        "+" | "-" | "+%" | "-%" => 9,
        "*" | "*%" | "/" | "%" => 10,
        _ => 0,
    }
}

pub(crate) fn reserved(s: &str) -> bool {
    matches!(
        s,
        "proc"
            | "uses"
            | "on"
            | "guard"
            | "else"
            | "if"
            | "let"
            | "return"
            | "stage"
            | "publish"
            | "cancel"
            | "view"
            | "slot"
            | "signal"
            | "read"
            | "acquire"
            | "bits"
            | "u32"
            | "u64"
            | "true"
            | "false"
            | "add_checked"
            | "sub_checked"
            | "mul_checked"
            | "offset_checked"
            | "distance_checked"
    )
}

struct Wire<'s> {
    width: u8,
    fields: BTreeMap<&'s str, Field>,
}

struct FinishDefinition<'s> {
    name: Token<'s>,
    actions: Vec<(Token<'s>, Token<'s>)>,
    used: bool,
}

pub(crate) type NameSlot = std::cell::OnceCell<Vec<String>>;

struct Parser<'s> {
    spaces: workspaces::Spaces<'s>,
    lexer: Lexer<'s>,
    current: Token<'s>,
    wires: BTreeMap<&'s str, Wire<'s>>,
    constants: BTreeMap<&'s str, (u64, Type)>,
    domains: BTreeMap<&'s str, usize>,
    definitions: Vec<Domain<'s>>,
    functions: BTreeSet<&'s str>,
    layouts: BTreeMap<&'s str, usize>,
    records: Vec<Record<'s>>,
    params: BTreeMap<&'s str, Type>,
    aliases: BTreeMap<&'s str, &'s str>,
    slices: BTreeMap<&'s str, (&'s str, Type)>,
    slice_sites: BTreeMap<&'s str, (usize, usize)>,
    result: Type,
    in_post: bool,
    fp: bool,
    compute: bool,
    in_pre: bool,
    exprs: Vec<Expression<'s>>,
    indices: BTreeMap<&'s str, u64>,
    static_indices: BTreeSet<&'s str>,
    stage_count: usize,
    remaining: usize,
    expanded: usize,
    family_budget: usize,
    family_tokens: usize,
    finish_words: usize,
    finishes: BTreeMap<&'s str, FinishDefinition<'s>>,
    loop_labels: BTreeMap<&'s str, Token<'s>>,
    when_depth: usize,
    retry_depth: usize,
    walk_depth: usize,
    induction_limit: Option<(&'s str, u32)>,
    expanding_family: bool,
    parsing_prefix: bool,
    contract_list: bool,
}

pub fn parse(lexer: Lexer<'_>) -> Result<Program<'_>> {
    parse_with_storage(lexer, &[])
}

pub fn parse_with_storage<'s>(mut lexer: Lexer<'s>, pool: &'s [NameSlot]) -> Result<Program<'s>> {
    let current = lexer.next_token()?;
    let mut parser = Parser {
        spaces: Default::default(),
        lexer,
        current,
        wires: BTreeMap::new(),
        constants: BTreeMap::new(),
        domains: BTreeMap::new(),
        definitions: numeric::definitions(),
        functions: BTreeSet::new(),
        layouts: BTreeMap::new(),
        records: Vec::new(),
        params: BTreeMap::new(),
        aliases: BTreeMap::new(),
        slices: BTreeMap::new(),
        slice_sites: BTreeMap::new(),
        result: Type::scalar(64, None),
        in_post: false,
        fp: false,
        compute: false,
        in_pre: false,
        exprs: Vec::new(),
        indices: BTreeMap::new(),
        static_indices: BTreeSet::new(),
        stage_count: 0,
        remaining: 4096,
        expanded: 0,
        family_budget: 4096,
        family_tokens: 0,
        finish_words: 0,
        finishes: BTreeMap::new(),
        loop_labels: BTreeMap::new(),
        when_depth: 0,
        retry_depth: 0,
        walk_depth: 0,
        induction_limit: None,
        expanding_family: false,
        parsing_prefix: false,
        contract_list: false,
    };
    parser.spaces.pool = pool;
    loop {
        match parser.current.text {
            "wire" => parser.wire()?,
            "workspace" => parser.workspace()?,
            "record" | "struct" => parser.record()?,
            "enum" | "error" | "address" => parser.enumeration()?,
            "const" => parser.constant()?,
            "value" => parser.value_class()?,
            _ => break,
        }
    }
    let mut procs = Vec::new();
    while parser.current.text != "<eof>" {
        let next = parser.procedure()?;
        if next.internal {
            parser.functions.insert(next.name.text);
        }
        procs.push(next);
    }
    if procs.is_empty() {
        return Err(parser.current.error("E02", "empty module"));
    }
    Ok(Program {
        exprs: parser.exprs,
        records: parser.records,
        domains: parser.definitions,
        procs,
    })
}

impl<'s> Parser<'s> {
    fn take(&mut self) -> Result<Token<'s>> {
        let token = self.take_word()?;
        if self.current.text == "." && self.spaces.contains(token.text) {
            self.take_word()?;
            let member = self.take_word()?;
            return self.spaces.member(token, member);
        }
        Ok(token)
    }

    fn take_word(&mut self) -> Result<Token<'s>> {
        let previous = self.current;
        if self.in_post && !self.indices.is_empty() {
            self.family_tokens += 1;
            if self.family_tokens > 131072 {
                return Err(previous.error("E81", "postcondition expansion exceeds 131072 tokens"));
            }
        } else if !self.indices.is_empty() || self.retry_depth > 0 {
            self.expanded += 1;
            if self.expanded > 131072 {
                return Err(previous.error("E81", "loop expansion exceeds 131072 tokens"));
            }
        }
        if previous.text == "<eof>" {
            return Err(previous.error("E02", "unexpected end of file"));
        }
        self.current = self.lexer.next_token()?;
        Ok(previous)
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        if self.current.text != text {
            let err = self
                .current
                .error("E02", format!("expected {text}, got {}", self.current.text));
            return Err(err);
        }
        self.take()?;
        Ok(())
    }

    fn accept(&mut self, text: &str) -> Result<bool> {
        if self.current.text != text {
            return Ok(false);
        }
        self.take()?;
        Ok(true)
    }

    fn name(&mut self) -> Result<Token<'s>> {
        let token = self.take()?;
        let first = token.text.as_bytes()[0];
        if (!first.is_ascii_alphabetic() && first != b'_') || reserved(token.text) {
            return Err(token.error("E03", "expected non-reserved identifier"));
        }
        Ok(token)
    }

    fn width(&mut self) -> Result<u8> {
        let token = self.take()?;
        match token.text {
            "u32" => Ok(32),
            "u64" => Ok(64),
            _ => Err(token.error("E04", "expected u32 or u64")),
        }
    }

    fn list<T>(&mut self, end: &str, item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        self.delimited(end, true, item)
    }

    fn delimited<T>(
        &mut self,
        end: &str,
        trailing: bool,
        mut item: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        let mut items = Vec::new();
        if self.current.text != end {
            loop {
                items.push(item(self)?);
                if !self.accept(",")? || (trailing && self.current.text == end) {
                    break;
                }
            }
        }
        self.expect(end)?;
        Ok(items)
    }

    fn wire(&mut self) -> Result<()> {
        self.expect("wire")?;
        let name = self.name()?;
        self.unique(name)?;
        self.expect(":")?;
        let width = self.width()?;
        self.expect("{")?;
        let mut fields = BTreeMap::new();
        let mut used = 0;
        while !self.accept("}")? {
            let key = self.name()?;
            if key.text == "pack" || fields.contains_key(key.text) {
                return Err(key.error("E43", "duplicate or reserved field name"));
            }
            self.expect(":")?;
            let start = self.nat()?;
            self.expect("..")?;
            let end = self.nat()?;
            self.expect(";")?;
            if start >= end || end > u64::from(width) {
                return Err(key.error("E40", "empty field or range outside word"));
            }
            let field = Field {
                offset: start as u8,
                length: (end - start) as u8,
            };
            let region = mask(field.length) << field.offset;
            if used & region != 0 {
                return Err(key.error("E41", "overlapping wire fields"));
            }
            used |= region;
            if key.text != "_" {
                fields.insert(key.text, field);
            }
        }
        if used != mask(width) {
            return Err(name.error("E42", "unassigned bits in wire layout"));
        }
        self.wires.insert(name.text, Wire { width, fields });
        Ok(())
    }

    fn procedure(&mut self) -> Result<Procedure<'s>> {
        let effectful = self.accept("internal")?;
        let internal = effectful || self.accept("fn")?;
        if effectful || !internal {
            self.expect("proc")?;
        }
        let name = self.name()?;
        self.unique(name)?;
        if internal && matches!(name.text, "raw" | "code") {
            return Err(name.error("E77", "reserved intrinsic name"));
        }
        self.expect("(")?;
        let mut params = self.list(")", Self::parameter)?;
        self.expect("->")?;
        let projections = self.spaces.parameters(name, &mut params)?;
        self.params = params.iter().map(|(n, t)| (n.text, *t)).collect();
        self.result = self.scalar()?;
        let result = self.result.width;
        self.fp = false;
        self.compute = false;
        let mut effects = if internal && !effectful && self.current.text != "uses" {
            vec![]
        } else {
            self.expect("uses")?;
            self.expect("[")?;
            self.list("]", Self::effect)?
        };
        if self.fp || self.compute {
            effects.retain(|e| !matches!(e.at.text, "fp" | "compute"));
        }
        let effects = self.spaces.effects(effects)?;
        for (param, ty) in &params {
            if ty.block
                && ty.writable()
                && !effects
                    .iter()
                    .any(|e| e.at.text == "write" && e.name.text == param.text)
            {
                return Err(param.error(
                    "E94",
                    "an edit block needs write permission, use loan for read-only access",
                ));
            }
        }
        let order = if self.accept("ordered")? {
            self.expect("[")?;
            Some(self.list("]", Self::name)?)
        } else {
            None
        };
        let contract_start = self.exprs.len();
        let mut ensures = Vec::new();
        let mut families = BTreeMap::new();
        let mut requires = Vec::new();
        while matches!(self.current.text, "ensures" | "requires") {
            let at = self.take()?;
            self.in_pre = at.text == "requires";
            if self.in_pre && (!internal || !ensures.is_empty()) {
                return Err(at.error(
                    "E75",
                    "requires is allowed on internal functions before ensures",
                ));
            }
            let destination = if self.in_pre {
                &mut requires
            } else {
                &mut ensures
            };
            if self.params.contains_key("result")
                || self.constants.contains_key("result")
                || self.spaces.contains("result")
            {
                return Err(at.error("E70", "result is reserved in postconditions"));
            }
            self.in_post = true;
            if self.accept("[")? {
                let prior = destination.len();
                self.contract_list = true;
                self.list("]", |p| p.contract_item(destination, &mut families))?;
                self.contract_list = false;
                if destination.len() == prior {
                    return Err(at.error("E70", "empty postcondition list"));
                }
            } else {
                destination.push(self.expr(1, 0)?);
                self.expect(";")?;
            }
            self.in_post = false;
        }
        let contract_reads = self.exprs[contract_start..].iter().any(|e| {
            matches!(
                e.kind,
                Expr::Index(..) | Expr::Old(..) | Expr::Member(..) | Expr::RowField(..)
            )
        });
        let body = if internal && !effectful && self.current.text == "=" {
            let at = self.take()?;
            let id = self.expr(1, 0)?;
            self.expect(";")?;
            vec![Statement {
                at,
                kind: Stmt::Return(id),
            }]
        } else {
            self.block(0)?
        };
        if let Some(def) = self
            .finishes
            .values()
            .filter(|d| !d.used)
            .min_by_key(|d| (d.name.line, d.name.column))
        {
            return Err(def
                .name
                .error("E61", "named finish must be used in the procedure"));
        }
        self.finishes.clear();
        self.slice_sites.clear();
        self.spaces.clear();
        Ok(Procedure {
            projections,
            loop_labels: std::mem::take(&mut self.loop_labels),
            aliases: std::mem::take(&mut self.aliases),
            slices: std::mem::take(&mut self.slices),
            internal,
            effectful,
            contract_reads,
            requires,
            name,
            params,
            result,
            returns: self.result.domain,
            ensures,
            families,
            effects,
            fp: self.fp,
            compute: self.compute,
            order,
            body,
        })
    }

    fn parameter(&mut self) -> Result<(Token<'s>, Type)> {
        let name = self.variable()?;
        self.expect(":")?;
        let at = self.current;
        let mode = match at.text {
            "own" => Mode::Own,
            "loan" => Mode::Loan,
            "edit" => Mode::Edit,
            _ => Mode::Plain,
        };
        if mode != Mode::Plain {
            self.take()?;
        }
        if self.spaces.layouts.contains_key(self.current.text) {
            let layout = self.take()?.text;
            return self.spaces.bind(name, layout, mode);
        }
        let (_, mut ty) = self.param_type(name)?;
        if ty.buffer && mode == Mode::Plain {
            return Err(name.error("E94", "a buffer needs loan, edit or own"));
        }
        if ty.block && !ty.buffer && !matches!(mode, Mode::Loan | Mode::Edit) {
            return Err(name.error("E94", "a block of records requires loan or edit"));
        }
        if mode != Mode::Plain
            && ty.kind != Kind::View
            && !(mode == Mode::Own && matches!(ty.kind, Kind::Slot | Kind::Receipt))
        {
            return Err(at.error("E94", "expected an object or an owned linear endpoint"));
        }
        ty.mode = mode;
        Ok((name, ty))
    }

    fn param_type(&mut self, name: Token<'s>) -> Result<(Token<'s>, Type)> {
        let buffer = self.current.text == "buffer"
            && !self.layouts.contains_key("buffer")
            && !self.domains.contains_key("buffer");
        let kind = match self.current.text {
            "buffer" if buffer => Kind::View,
            "view" => Kind::View,
            "slot" => Kind::Slot,
            "receipt" => Kind::Receipt,
            "signal" => Kind::Signal,
            id if self.layouts.contains_key(id) => {
                return Ok((name, self.resource_type(Kind::View)?));
            }
            _ => return Ok((name, self.scalar()?)),
        };
        self.take()?;
        self.expect("<")?;
        if kind != Kind::Signal && self.layouts.contains_key(self.current.text) {
            let mut ty = self.resource_type(kind)?;
            if kind == Kind::View && self.accept(",")? {
                let n = self.nat()?;
                let stride = self.records[ty.record.expect("record array")].bytes as u64;
                if buffer && !(1..=(i32::MAX as u64 / stride)).contains(&n) {
                    return Err(name.error("E04", "buffer byte length must be in 1..2147483647"));
                }
                if !buffer && !(1..=64).contains(&n) {
                    return Err(name.error("E04", "record count must be 1..64"));
                }
                ty.block = true;
                ty.buffer = buffer;
                ty.count = n as u32;
            } else if buffer {
                return Err(name.error("E04", "a buffer needs an element count"));
            }
            self.expect(">")?;
            return Ok((name, ty));
        }
        let element = if kind == Kind::View
            && numeric::builtin(self.current.text).is_some()
            && !self.domains.contains_key(self.current.text)
        {
            self.scalar()?
        } else {
            Type::scalar(self.width()?, None)
        };
        let count = if kind == Kind::Signal {
            1
        } else {
            self.expect(",")?;
            let n = self.nat()?;
            if buffer && !(1..=(i32::MAX as u64 / u64::from(element.width / 8))).contains(&n) {
                return Err(name.error("E04", "buffer byte length must be in 1..2147483647"));
            }
            if !buffer && !(1..=64).contains(&n) {
                return Err(name.error("E04", "array length must be 1..64"));
            }
            n as u32
        };
        self.expect(">")?;
        Ok((
            name,
            Type {
                mode: Mode::Plain,
                kind,
                width: element.width,
                count,
                block: false,
                buffer,
                record: None,
                domain: element.domain,
            },
        ))
    }

    fn effect(&mut self) -> Result<Effect<'s>> {
        let at = self.take()?;
        if matches!(at.text, "fp" | "compute") {
            let flag = if at.text == "fp" {
                &mut self.fp
            } else {
                &mut self.compute
            };
            if *flag {
                return Err(at.error("E23", format!("duplicate {} profile", at.text)));
            }
            *flag = true;
            return Ok(Effect {
                at,
                name: at,
                success: None,
                fields: None,
            });
        }
        if !matches!(
            at.text,
            "read" | "write" | "publish" | "acquire" | "consume"
        ) {
            return Err(at.error("E05", "unknown effect"));
        }
        self.expect("(")?;
        let name = self.name()?;
        let fields = if at.text == "write" && self.current.text == "." {
            let mut mask = 0u64;
            let mut base = name;
            loop {
                if base.text != name.text {
                    return Err(base.error("E23", "use a separate write effect for each record"));
                }
                let bit = 1u64 << self.member(base)?;
                if mask & bit != 0 {
                    return Err(base.error("E23", "duplicate field in write effect"));
                }
                mask |= bit;
                if !self.accept(",")? {
                    break;
                }
                base = self.name()?;
            }
            Some(mask)
        } else {
            None
        };
        self.expect(")")?;
        let success = if matches!(at.text, "publish" | "consume") {
            self.expect("on")?;
            Some(self.status()?)
        } else {
            None
        };
        Ok(Effect {
            at,
            name,
            success,
            fields,
        })
    }

    fn finish_definition(&mut self) -> Result<bool> {
        let mut peek = self.lexer.clone();
        let name = peek.next_token()?;
        if !name
            .text
            .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            || peek.next_token()?.text != "="
        {
            return Ok(false);
        }
        self.expect("finish")?;
        let name = self.name()?;
        self.unique(name)?;
        if self.params.contains_key(name.text)
            || self.finishes.contains_key(name.text)
            || self.loop_labels.contains_key(name.text)
        {
            return Err(name.error("E11", "duplicate or shadowed finish name"));
        }
        self.expect("=")?;
        let actions = self.finish_actions()?;
        for (_, endpoint) in &actions {
            if !self
                .params
                .get(endpoint.text)
                .is_some_and(|ty| matches!(ty.kind, Kind::Slot | Kind::Receipt))
            {
                return Err(endpoint.error("E20", "expected a declared linear endpoint"));
            }
        }
        self.expect(";")?;
        self.finishes.insert(
            name.text,
            FinishDefinition {
                name,
                actions,
                used: false,
            },
        );
        Ok(true)
    }

    fn finish_actions(&mut self) -> Result<Vec<(Token<'s>, Token<'s>)>> {
        self.expect("[")?;
        self.list("]", |p| {
            let op = p.take()?;
            if !matches!(op.text, "publish" | "cancel" | "consume" | "retain") {
                return Err(op.error("E61", "expected a resource disposition"));
            }
            Ok((op, p.name()?))
        })
    }

    fn block(&mut self, depth: usize) -> Result<Block<'s>> {
        if depth >= MAX_DEPTH {
            return Err(self.current.error("E90", "block nesting limit exceeded"));
        }
        self.expect("{")?;
        let mut body = Vec::new();
        while !self.accept("}")? {
            if depth == 0 && self.current.text == "finish" && self.finish_definition()? {
                continue;
            }
            body.push(self.statement(depth + 1)?);
        }
        Ok(body)
    }

    fn failure(&mut self, depth: usize) -> Result<Block<'s>> {
        if matches!(
            self.current.text,
            "return" | "cancel" | "publish" | "consume" | "retain" | "finish"
        ) {
            return Ok(vec![self.statement(depth)?]);
        }
        self.block(depth)
    }

    fn alias(&mut self, source: Token<'s>, dest: Token<'s>) -> Result<()> {
        let root = self
            .aliases
            .get(source.text)
            .copied()
            .unwrap_or(source.text);
        let ty = *self
            .params
            .get(root)
            .filter(|ty| matches!(ty.kind, Kind::View | Kind::Slot | Kind::Receipt))
            .ok_or_else(|| source.error("E94", "expected an object, slot or receipt"))?;
        if self.params.contains_key(dest.text) && self.aliases.get(dest.text) != Some(&root) {
            return Err(dest.error("E11", "resource binding shadows another name"));
        }
        self.aliases.insert(dest.text, root);
        self.params.insert(dest.text, ty);
        Ok(())
    }

    // Parse the nonrecursive portion before descending into an else arm.
    fn binding(&mut self, mut at: Token<'s>) -> Result<Statement<'s>> {
        let mut name = self.variable()?;
        let first = self.current.text.as_bytes()[0];
        let mutable = name.text == "mut" && (first.is_ascii_alphabetic() || first == b'_');
        if mutable {
            name = self.variable()?;
        }
        let annotation = if self.accept(":")? {
            Some(self.scalar()?)
        } else {
            None
        };
        self.expect("=")?;
        let kind = if self.current.text == "move" {
            at = self.take()?;
            if mutable || annotation.is_some() {
                return Err(name.error("E94", "a move needs a fresh unannotated binding"));
            }
            let source = self.name()?;
            self.alias(source, name)?;
            self.expect(";")?;
            Stmt::Move(source, name)
        } else if matches!(
            self.current.text,
            "add_checked" | "sub_checked" | "mul_checked" | "offset_checked" | "distance_checked"
        ) {
            at = self.take()?;
            if mutable {
                return Err(at.error(
                    "E82",
                    "bind a checked result before using it as a mutable local",
                ));
            }
            self.expect("(")?;
            let left = self.expr(1, 0)?;
            self.expect(",")?;
            let right = self.expr(1, 0)?;
            self.expect(")")?;
            self.expect("else")?;
            Stmt::Checked {
                name,
                annotation,
                left,
                right,
                failure: Vec::new(),
            }
        } else {
            let value = self.expr(1, 0)?;
            let node = &self.exprs[value];
            if matches!(node.at.text, "slice" | "slice_mut")
                && (self.current.text == "else" || !self.functions.contains(node.at.text))
                && let Expr::Call(args) = &node.kind
            {
                if mutable || annotation.is_some() {
                    return Err(name.error("E94", "a slice needs a fresh immutable binding"));
                }
                at = node.at;
                let [source, offset, length] = args.as_slice() else {
                    return Err(
                        at.error("E77", "expected a source, an offset and a constant length")
                    );
                };
                let binding = self.slice_binding(at, name, *source, *offset, *length)?;
                Stmt::Slice(Box::new(binding))
            } else if self.current.text == "else"
                && matches!(node.at.text, "div_checked" | "rem_checked" | "fit")
                && let Expr::Call(args) = &node.kind
            {
                at = node.at;
                if mutable {
                    return Err(at.error(
                        "E82",
                        "bind a checked result before using it as a mutable local",
                    ));
                }
                if at.text == "fit" {
                    let &[source] = args.as_slice() else {
                        return Err(at.error("E02", "fit needs one operand"));
                    };
                    let dest = crate::casts::type_check(at, annotation)?;
                    self.expect("else")?;
                    Stmt::Fit {
                        name,
                        dest,
                        source,
                        failure: Vec::new(),
                    }
                } else {
                    let &[left, right] = args.as_slice() else {
                        return Err(at.error("E02", "checked division needs two operands"));
                    };
                    self.expect("else")?;
                    Stmt::Checked {
                        name,
                        annotation,
                        left,
                        right,
                        failure: Vec::new(),
                    }
                }
            } else {
                self.expect(";")?;
                Stmt::Let {
                    mutable,
                    name,
                    annotation,
                    value,
                }
            }
        };
        Ok(Statement { at, kind })
    }

    fn statement(&mut self, depth: usize) -> Result<Statement<'s>> {
        if depth > MAX_DEPTH {
            return Err(self.current.error("E90", "block nesting limit exceeded"));
        }
        let at = self.statement_head()?;
        let next_identifier = self.current.text.as_bytes()[0].is_ascii_alphabetic()
            || self.current.text.starts_with('_');
        let kind = match at.text {
            "do" if matches!(self.current.text, "{" | "limit") => self.retry(at, depth)?,
            "loan" | "edit" if next_identifier => {
                let source = self.name()?;
                self.expect("as")?;
                let dest = self.variable()?;
                self.alias(source, dest)?;
                Stmt::Scope {
                    borrow: Some(Box::new((source, dest))),
                    index: None,
                    body: self.block(depth)?,
                    discard: false,
                }
            }
            "drop" if next_identifier => {
                let name = self.name()?;
                self.expect(";")?;
                Stmt::Drop(name)
            }
            "when" if matches!(self.current.text, "(" | "{") => self.when_statement(at, depth)?,
            "for" => self.iterations(at, depth)?,
            "let" => {
                let mut binding = self.binding(at)?;
                if let Stmt::Checked { failure, .. } | Stmt::Fit { failure, .. } = &mut binding.kind
                {
                    *failure = self.failure(depth)?;
                }
                if let Stmt::Slice(part) = &mut binding.kind
                    && let Some(failure) = &mut part.failure
                {
                    *failure = self.failure(depth)?;
                }
                return Ok(binding);
            }
            "guard" => {
                let condition = self.condition(0)?;
                self.expect("else")?;
                Stmt::Guard(condition, self.failure(depth)?)
            }
            "if" => {
                let condition = self.condition(0)?;
                let yes = self.block(depth)?;
                let no = if self.accept("else")? {
                    if self.current.text == "if" {
                        vec![self.statement(depth + 1)?]
                    } else {
                        self.block(depth)?
                    }
                } else {
                    vec![]
                };
                Stmt::If(condition, yes, no)
            }
            _ if matches!(at.text, "stage" | "store")
                || (at.text != "finish"
                    && self.params.contains_key(at.text)
                    && matches!(self.current.text, "." | "[")) =>
            {
                self.store_statement(at)?
            }
            "publish" | "cancel" | "consume" | "retain" => {
                let slot = self.name()?;
                self.expect("->")?;
                let result = self.expr(1, 0)?;
                self.expect(";")?;
                Stmt::Finish {
                    actions: vec![(at, slot)],
                    result,
                }
            }
            "finish" => self.finish_statement()?,
            "return" => {
                let value = self.expr(1, 0)?;
                self.expect(";")?;
                Stmt::Return(value)
            }
            _ if (at.text.as_bytes()[0].is_ascii_alphabetic() || at.text.starts_with('_'))
                && matches!(
                    self.current.text,
                    "=" | "+"
                        | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "+%"
                        | "-%"
                        | "*%"
                        | "&"
                        | "|"
                        | "^"
                        | "<<"
                        | ">>"
                ) =>
            {
                let op = if self.current.text == "=" {
                    None
                } else {
                    Some(self.take()?)
                };
                self.expect("=")?;
                let mut value = self.expr(1, 0)?;
                if let Some(operator) = op {
                    let old = self.push(at, Expr::Name);
                    value = self.push(operator, Expr::Binary(old, value));
                }
                self.expect(";")?;
                Stmt::Assign(at, value)
            }
            _ => return Err(at.error("E02", "unexpected statement")),
        };
        Ok(Statement { at, kind })
    }

    fn push(&mut self, at: Token<'s>, kind: Expr<'s>) -> Id {
        let id = self.exprs.len();
        self.exprs.push(Expression {
            at,
            kind,
            induction: None,
        });
        id
    }

    fn wire_expr(&mut self, layout: Token<'s>, depth: usize) -> Result<Id> {
        let name = layout.text;
        if !self.wires.contains_key(name) {
            return Err(layout.error("E44", "unknown wire layout"));
        }
        self.expect(".")?;
        let key = self.name()?;
        self.expect("(")?;
        let wire = &self.wires[name];
        let width = wire.width;
        let kind = if key.text != "pack" {
            let field = *wire
                .fields
                .get(key.text)
                .ok_or_else(|| key.error("E44", "unknown or reserved field"))?;
            let base = self.expr(1, depth)?;
            self.expect(")")?;
            Expr::Bits {
                base,
                offset: field.offset.into(),
                length: field.length.into(),
                width: Some(width),
            }
        } else {
            let total = wire.fields.len();
            let mut used = BTreeSet::new();
            let values = self.delimited(")", false, |p| {
                let field = p.name()?;
                let spec = *p.wires[name]
                    .fields
                    .get(field.text)
                    .ok_or_else(|| field.error("E44", "unknown or reserved field"))?;
                if !used.insert(field.text) {
                    return Err(field.error("E45", "duplicate field assignment"));
                }
                p.expect("=")?;
                Ok((spec, p.expr(1, depth)?))
            })?;
            if values.len() != total {
                return Err(key.error("E45", "missing field assignment"));
            }
            Expr::Pack { width, values }
        };
        Ok(self.push(key, kind))
    }

    fn named_expression(&mut self, depth: usize) -> Result<Id> {
        let name = if matches!(self.current.text, "u32" | "u64") {
            let token = self.take()?;
            if self.current.text != "(" {
                return Err(token.error("E03", "expected non-reserved identifier"));
            }
            token
        } else {
            self.name()?
        };
        Ok(
            if name.text == "when" && matches!(self.current.text, "(" | "{") {
                if self.in_post {
                    return Err(name.error("E70", "when is executable syntax"));
                }
                self.when_expression(name, depth)?
            } else if let Some(&v) = self.indices.get(name.text) {
                let id = self.push(name, Expr::Literal(v));
                if !self.in_post {
                    self.exprs[id].induction = Some(IndexUse {
                        name: name.text,
                        origin: v,
                    });
                }
                id
            } else if self.in_post && name.text == "result" {
                if self.in_pre {
                    return Err(name.error("E75", "result is unavailable before the call"));
                }
                self.push(name, Expr::Name)
            } else if self.in_post
                && matches!(name.text, "reads" | "observed" | "before")
                && self.current.text == "("
            {
                if self.in_pre {
                    return Err(name.error("E75", "acquire history is unavailable before the call"));
                }
                self.expect("(")?;
                let signal = self.name()?;
                let index = if name.text != "reads" {
                    self.expect(",")?;
                    Some(self.expr(1, depth + 1)?)
                } else {
                    None
                };
                let op = if name.text == "before" {
                    self.expect(",")?;
                    let other = self.name()?;
                    self.expect(",")?;
                    let second = self.expr(1, depth + 1)?;
                    Expr::Before(Box::new([
                        (signal, index.expect("first index")),
                        (other, second),
                    ]))
                } else {
                    Expr::History(signal, index)
                };
                self.expect(")")?;
                self.push(name, op)
            } else if self.in_post
                && matches!(
                    name.text,
                    "published" | "cancelled" | "consumed" | "retained" | "unwritten"
                )
                && self.accept("(")?
            {
                if self.in_pre && name.text == "unwritten" {
                    return Err(name.error("E75", "write history is unavailable before the call"));
                }
                let operand = self.name()?;
                self.expect(")")?;
                if name.text == "unwritten" && self.spaces.contains(operand.text) {
                    self.untouched(name, operand)?
                } else {
                    self.push(name, Expr::Outcome(operand))
                }
            } else if self.in_post && name.text == "old" && self.accept("(")? {
                let id = self.expr(1, depth + 1)?;
                self.expect(")")?;
                if !matches!(
                    self.exprs[id].kind,
                    Expr::Member(_) | Expr::Index(_) | Expr::RowField(..)
                ) {
                    return Err(name.error("E70", "old() expects a memory field or cell"));
                }
                self.push(name, Expr::Old(id))
            } else if self.current.text == "("
                && !self.domains.contains_key(name.text)
                && (self.in_post || !self.functions.contains(name.text))
                && let Some(target) = crate::casts::destination(name.text)
            {
                self.take()?;
                let operand = self.expr(1, depth + 1)?;
                self.expect(")")?;
                self.push(name, Expr::Convert(operand, target))
            } else if self.in_post
                && self.current.text == "("
                && let Some(target) = crate::casts::predicate(name.text)
            {
                self.take()?;
                let operand = self.expr(1, depth + 1)?;
                self.expect(")")?;
                self.push(name, Expr::Fits(operand, target))
            } else if self.in_post
                && name.text == "equal_or_both_nan"
                && !self.domains.contains_key(name.text)
                && self.accept("(")?
            {
                if !self.fp {
                    return Err(name.error("E18", "equal_or_both_nan needs uses [fp]"));
                }
                let left = self.expr(1, depth + 1)?;
                self.expect(",")?;
                let right = self.expr(1, depth + 1)?;
                self.expect(")")?;
                self.push(name, Expr::Binary(left, right))
            } else if self.fp && crate::real::unary(name.text) && self.accept("(")? {
                let child = self.expr(1, depth + 1)?;
                self.expect(")")?;
                self.push(name, Expr::Floating(child))
            } else if matches!(name.text, "code" | "raw") && self.accept("(")? {
                let child = self.expr(1, depth + 1)?;
                self.expect(")")?;
                self.push(name, Expr::Code(child))
            } else if let Some(&(v, ty)) = self.constants.get(name.text) {
                self.push(name, Expr::Constant(v, ty))
            } else if self.current.text == "(" && self.domains.contains_key(name.text) {
                self.take()?;
                let id = self.domains[name.text];
                if self.definitions[id].value.is_none() {
                    return Err(name.error("E91", "only value classes have numeric constructors"));
                }
                let inner = self.expr(1, depth + 1)?;
                self.expect(")")?;
                self.push(name, Expr::Wrap(inner, id))
            } else if self.current.text == "." && self.domains.contains_key(name.text) {
                let (v, ty) = self.variant(name)?;
                self.push(name, Expr::Constant(v, ty))
            } else if self.current.text == "."
                && !self.wires.contains_key(name.text)
                && self.definitions.iter().any(|d| d.value.is_some())
                && self
                    .params
                    .get(name.text)
                    .is_none_or(|p| p.record.is_none())
            {
                self.push(name, Expr::Name)
            } else if self.current.text == "."
                && self.params.contains_key(name.text)
                && !self.wires.contains_key(name.text)
            {
                let member = self.member(name)?;
                self.push(name, Expr::Member(member))
            } else if self.current.text == "." {
                self.wire_expr(name, depth + 1)?
            } else if self.current.text == "[" {
                let block = self.params.get(name.text).is_some_and(|ty| ty.block);
                if block {
                    self.expect("[")?;
                } else {
                    self.indexed(name)?;
                }
                let index = if self.in_post && self.indices.contains_key(self.current.text) {
                    let source = self.take()?;
                    let value = self.displaced_index(self.indices[source.text])?;
                    self.push(source, Expr::Literal(value))
                } else {
                    self.expr(1, depth + 1)?
                };
                self.expect("]")?;
                if block {
                    if self.current.text != "." {
                        return Err(
                            name.error("E51", "a block read needs an indexed record and a field")
                        );
                    }
                    let field = self.member_at(name, true)?;
                    self.push(name, Expr::RowField(index, field))
                } else {
                    self.push(name, Expr::Index(index))
                }
            } else if self.current.text == "(" {
                if self.in_post {
                    return Err(name.error("E70", "contracts cannot call executable functions"));
                }
                self.take()?;
                let args = self.list(")", |p| p.expr(1, depth + 1))?;
                let args = self.group_arguments(name, args)?;
                if !matches!(name.text, "slice" | "slice_mut") || self.functions.contains(name.text)
                {
                    for &arg in &args {
                        let operand = &mut self.exprs[arg];
                        if matches!(operand.kind, Expr::Name)
                            && let Some((_, ty)) = self.slices.get(operand.at.text)
                        {
                            operand.kind = Expr::Reference(operand.at, ty.writable(), None);
                        }
                    }
                }
                self.push(name, Expr::Call(args))
            } else {
                self.push(name, Expr::Name)
            },
        )
    }

    fn expr(&mut self, min: u8, depth: usize) -> Result<Id> {
        self.parse_expr(min, depth, true)
    }

    fn condition(&mut self, depth: usize) -> Result<Id> {
        self.parse_expr(1, depth, true)
    }

    fn parse_expr(&mut self, min: u8, depth: usize, allow_interval: bool) -> Result<Id> {
        if depth >= MAX_DEPTH {
            return Err(self
                .current
                .error("E90", "expression nesting limit exceeded"));
        }
        let at = self.current;
        let mut left = match at.text {
            "&" => {
                if self.in_post {
                    return Err(at.error("E70", "contracts cannot create borrows"));
                }
                self.take()?;
                let name = self.name()?;
                let mutable = name.text == "mut"
                    && self
                        .current
                        .text
                        .as_bytes()
                        .first()
                        .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_');
                let name = if mutable { self.name()? } else { name };
                let row = if self.accept("[")? {
                    let index = self.expr(1, depth + 1)?;
                    self.expect("]")?;
                    Some(index)
                } else {
                    None
                };
                self.push(at, Expr::Reference(name, mutable, row))
            }
            "-" => {
                self.take()?;
                if self.current.text.as_bytes()[0].is_ascii_digit()
                    && crate::real::decimal(self.current.text)
                {
                    let value = self.take()?;
                    self.push(at, Expr::Decimal(value.text))
                } else if self.current.text.as_bytes()[0].is_ascii_digit() {
                    let value = self.take()?.number()?;
                    self.push(at, Expr::Literal(value))
                } else {
                    let inner = self.expr(11, depth + 1)?;
                    self.push(at, Expr::Neg(inner))
                }
            }
            "all" if self.in_post && !self.expanding_family && self.family_start()? => {
                self.prefix(depth + 1)?
            }
            "true" | "false" => {
                self.take()?;
                self.push(
                    at,
                    Expr::Constant(u64::from(at.text == "true"), Type::scalar(1, None)),
                )
            }
            "!" => {
                self.take()?;
                let inner = self.expr(11, depth + 1)?;
                self.push(at, Expr::Not(inner))
            }
            "(" => {
                self.take()?;
                let inner = self.expr(1, depth + 1)?;
                self.expect(")")?;
                inner
            }
            "bits" => {
                self.take()?;
                self.expect("(")?;
                let base = self.expr(1, depth + 1)?;
                self.expect(",")?;
                let offset = self.nat()?;
                self.expect(",")?;
                let length = self.nat()?;
                self.expect(")")?;
                self.push(
                    at,
                    Expr::Bits {
                        base,
                        offset,
                        length,
                        width: None,
                    },
                )
            }
            "acquire" => {
                self.take()?;
                self.expect("(")?;
                let signal = self.name()?;
                self.expect(")")?;
                self.push(at, Expr::Acquire(signal))
            }
            text if text.as_bytes()[0].is_ascii_digit() => {
                let value = self.take()?;
                if crate::real::decimal(text) {
                    self.push(at, Expr::Decimal(text))
                } else {
                    self.push(at, Expr::Literal(value.number()?))
                }
            }
            _ => self.named_expression(depth)?,
        };
        if self.current.text == "." && self.definitions.iter().any(|d| d.value.is_some()) {
            self.take()?;
            let member = self.name()?;
            left = self.push(member, Expr::Unbox(left));
        }
        while precedence(self.current.text) >= min.max(if self.in_post { 1 } else { 2 })
            || (min <= 4
                && (allow_interval || self.current.line == at.line)
                && matches!(self.current.text, "is" | "!" | "in"))
        {
            let op = self.take()?;
            // Leave an 'in' starting a new when arm to the pattern parser.
            if op.text == "in" || (op.text == "!" && self.current.text == "in") {
                let negative = op.text == "!";
                if negative {
                    self.expect("in")?;
                }
                let (first, last) = self.interval_bounds(op)?;
                left = self.push(
                    op,
                    Expr::Interval(Box::new(Interval {
                        value: left,
                        first,
                        last,
                        negative,
                    })),
                );
                continue;
            }
            if matches!(op.text, "is" | "!") {
                if op.text == "!" {
                    self.expect("is")?;
                }
                let ty = self.name()?;
                let &id = self
                    .domains
                    .get(ty.text)
                    .filter(|&&id| !self.definitions[id].address)
                    .ok_or_else(|| {
                        ty.error("E93", "expected a value class, enum or error domain")
                    })?;
                left = self.push(op, Expr::Is(left, id, op.text == "!"));
                continue;
            }
            if matches!(op.text, "&&" | "||")
                && matches!(
                    self.current.text,
                    ";" | ")" | "]" | "," | "{" | "}" | "->" | "else" | "&&" | "||" | "<eof>"
                )
            {
                let mut err = op.error("E02", format!("missing operand after {}", op.text));
                err.hint = Some(format!(
                    "Add a boolean expression after {}, for example ready != 0.",
                    op.text
                ));
                return Err(err);
            }
            let right = self.parse_expr(
                precedence(op.text) + u8::from(op.text != "=>"),
                depth + 1,
                allow_interval,
            )?;
            let kind = if !self.in_post && matches!(op.text, "&&" | "||") {
                let short = op.text == "||";
                let flag = self.push(op, Expr::Constant(u64::from(short), Type::scalar(1, None)));
                if short {
                    Expr::Select(left, flag, right)
                } else {
                    Expr::Select(left, right, flag)
                }
            } else {
                Expr::Binary(left, right)
            };
            left = self.push(op, kind);
        }
        Ok(left)
    }
}
