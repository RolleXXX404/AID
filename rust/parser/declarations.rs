//! Closed module declarations. No evaluation can read a resource or call out.
use super::*;

impl<'s> Parser<'s> {
    pub(super) fn unique(&self, name: Token<'s>) -> Result<()> {
        if self.constants.contains_key(name.text)
            || self.wires.contains_key(name.text)
            || self.domains.contains_key(name.text)
            || self.layouts.contains_key(name.text)
            || self.spaces.layouts.contains_key(name.text)
        {
            return Err(name.error("E11", "duplicate module declaration"));
        }
        Ok(())
    }

    pub(super) fn variable(&mut self) -> Result<Token<'s>> {
        let t = self.name()?;
        if self.spaces.contains(t.text) || t.text.contains('.') {
            return Err(t.error("E11", "cannot shadow a workspace or projected field"));
        }
        if self.indices.contains_key(t.text) {
            return Err(t.error("E11", "cannot shadow a loop index"));
        }
        if !self.wires.contains_key(t.text) {
            self.unique(t)?;
        }
        Ok(t)
    }

    pub(super) fn scalar(&mut self) -> Result<Type> {
        if let Some(id) = self
            .domains
            .get(self.current.text)
            .copied()
            .or_else(|| numeric::builtin(self.current.text))
        {
            self.take()?;
            Ok(Type::scalar(self.definitions[id].width, Some(id)))
        } else if matches!(self.current.text, "bool" | "boolean") {
            self.take()?;
            Ok(Type::scalar(1, None))
        } else {
            Ok(Type::scalar(self.width()?, None))
        }
    }

    pub(super) fn nat(&mut self) -> Result<u64> {
        let t = self.take()?;
        if let Some(&i) = self.indices.get(t.text) {
            if !self.in_post {
                self.static_indices.insert(t.text);
            }
            Ok(i)
        } else if let Some(&(value, ty)) = self.constants.get(t.text) {
            if !ty.unsigned() {
                return Err(t.error("E55", "integer constant required"));
            }
            Ok(value)
        } else {
            t.number()
        }
    }

    pub(super) fn displaced_index(&mut self, origin: u64) -> Result<u64> {
        if !matches!(self.current.text, "+" | "-") {
            return Ok(origin);
        }
        let op = self.take()?;
        if self.indices.contains_key(self.current.text) {
            return Err(self
                .current
                .error("E02", "expected a constant displacement"));
        }
        let shift = self.nat()?;
        if op.text == "+" {
            origin.checked_add(shift)
        } else {
            origin.checked_sub(shift)
        }
        .ok_or_else(|| op.error("E16", "index displacement is outside u64"))
    }

    pub(super) fn variant(&mut self, t: Token<'s>) -> Result<(u64, Type)> {
        let id = self.domains[t.text];
        self.expect(".")?;
        let key = self.name()?;
        let definition = &self.definitions[id];
        if definition.value.is_some() {
            return Err(key.error("E91", "use a value class constructor"));
        }
        if definition.address {
            return Err(key.error("E58", "an address has no variants"));
        }
        let value = definition.variants.get(key.text).ok_or_else(|| {
            key.error(
                "E52",
                format!("unknown {} variant {}", definition.name, key.text),
            )
            .note(
                definition.at,
                format!(
                    "variants: {}",
                    definition
                        .variants
                        .keys()
                        .copied()
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )
            .suggest(key.text, definition.variants.keys().copied())
        })?;
        Ok((*value, Type::scalar(definition.width, Some(id))))
    }

    fn separator(&mut self) -> Result<()> {
        if self.current.text != "}" && !self.accept(",")? {
            self.expect(";")?;
        }
        Ok(())
    }

    pub(super) fn constant(&mut self) -> Result<()> {
        self.expect("const")?;
        let name = self.name()?;
        self.unique(name)?;
        self.expect(":")?;
        let ty = self.scalar()?;
        self.expect("=")?;
        let expr = self.expr(1, 0)?;
        let value = self.eval(expr, ty, 0)?;
        self.expect(";")?;
        self.constants.insert(name.text, (value, ty));
        Ok(())
    }

    fn eval(&self, id: Id, ty: Type, depth: usize) -> Result<u64> {
        let expr = &self.exprs[id];
        let t = expr.at;
        if depth >= MAX_DEPTH {
            return Err(t.error("E90", "constant expression nesting limit exceeded"));
        }
        let max = mask(ty.width);
        if let Expr::Constant(v, other) = expr.kind {
            if ty.domain != other.domain {
                return Err(t.error("E55", "constant domain mismatch"));
            }
            if ty.width != other.width {
                return Err(t.error("E12", "constant width mismatch"));
            }
            return Ok(v);
        }
        if ty.width == 1 {
            return match expr.kind {
                Expr::Select(test, yes, no) if matches!(t.text, "&&" | "||") => {
                    let cond = self.eval(test, ty, depth + 1)?;
                    let a = self.eval(yes, ty, depth + 1)?;
                    let b = self.eval(no, ty, depth + 1)?;
                    Ok(if cond == 1 { a } else { b })
                }
                Expr::Not(x) => Ok(1 - self.eval(x, ty, depth + 1)?),
                Expr::Binary(x, y) if matches!(t.text, "==" | "!=") => {
                    let a = self.eval(x, ty, depth + 1)?;
                    let b = self.eval(y, ty, depth + 1)?;
                    Ok(u64::from((a == b) == (t.text == "==")))
                }
                _ => Err(t.error("E53", "expected a boolean constant")),
            };
        }
        if numeric::floating(ty.domain) {
            let bad = || t.error("E10", "floating literal out of range");
            return match expr.kind {
                Expr::Literal(k) => {
                    crate::real::integer(k, t.text == "-", ty.width).ok_or_else(bad)
                }
                Expr::Decimal(digits) => {
                    crate::real::literal(digits, t.text == "-", ty.width).ok_or_else(bad)
                }
                Expr::Neg(inner) => {
                    crate::real::constant(t, self.eval(inner, ty, depth + 1)?, None, ty.width)
                }
                Expr::Binary(x, y) if matches!(t.text, "+" | "-" | "*" | "/") => {
                    crate::real::constant(
                        t,
                        self.eval(x, ty, depth + 1)?,
                        Some(self.eval(y, ty, depth + 1)?),
                        ty.width,
                    )
                }
                _ => Err(t.error("E53", "expected a closed floating expression")),
            };
        }
        if numeric::signed(ty.domain) {
            return match expr.kind {
                Expr::Literal(k) => numeric::literal(t, k, ty.width)
                    .ok_or_else(|| t.error("E10", "signed constant too wide")),
                Expr::Neg(inner) => {
                    numeric::constant(t, 0, self.eval(inner, ty, depth + 1)?, ty.width)
                }
                Expr::Binary(x, y) if precedence(t.text) > 4 => numeric::constant(
                    t,
                    self.eval(x, ty, depth + 1)?,
                    self.eval(y, ty, depth + 1)?,
                    ty.width,
                ),
                _ => Err(t.error("E53", "expected a closed signed expression")),
            };
        }
        if matches!(expr.kind, Expr::Literal(_)) && t.text == "-" {
            return Err(t.error("E10", "unsigned literal required"));
        }
        if let Expr::Wrap(inner, domain) = expr.kind
            && ty.domain == Some(domain)
        {
            let d = self.definitions[domain].value.expect("value class");
            let n = self.eval(inner, Type::scalar(ty.width, None), depth + 1)?;
            if !(d.low..=d.high).contains(&n) {
                return Err(t.error("E91", "out of range value class constant"));
            }
            return Ok(n);
        }
        if let Expr::Unbox(inner) = expr.kind
            && ty.domain.is_none()
            && let Expr::Constant(n, other) = self.exprs[inner].kind
        {
            if !other
                .domain
                .and_then(|id| self.definitions[id].value)
                .is_some_and(|d| d.member == t.text)
            {
                return Err(t.error("E91", "unknown value class member"));
            }
            if ty.width != other.width {
                return Err(t.error("E12", "width mismatch"));
            }
            return Ok(n);
        }
        if ty.domain.is_some() {
            return Err(t.error("E55", "expected a domain member"));
        }
        let invalid = || t.error("E53", "expected a closed integer constant expression");
        match expr.kind {
            Expr::Literal(v) if v <= max => Ok(v),
            Expr::Literal(_) => Err(t.error("E10", "constant too wide")),
            Expr::Code(index) if t.text == "code" => {
                if let Expr::Constant(_, other) = self.exprs[index].kind
                    && (numeric::signed(other.domain) || numeric::floating(other.domain))
                {
                    return Err(t.error("E55", "signed integers are not nominal codes"));
                }
                if let Expr::Constant(k, other) = self.exprs[index].kind
                    && other
                        .domain
                        .is_some_and(|id| self.definitions[id].value.is_none())
                {
                    if other.width != ty.width {
                        return Err(t.error("E12", "code width mismatch"));
                    }
                    Ok(k)
                } else {
                    Err(invalid())
                }
            }
            Expr::Binary(x, y) if precedence(t.text) > 4 => {
                let a = self.eval(x, ty, depth + 1)?;
                let b = self.eval(y, ty, depth + 1)?;
                let value = match t.text {
                    "+" => a.checked_add(b),
                    "-" => a.checked_sub(b),
                    "*" => a.checked_mul(b),
                    "/" | "%" if b == 0 => {
                        return Err(t.error("E17", "zero divisor in constant expression"));
                    }
                    "/" => Some(a / b),
                    "%" => Some(a % b),
                    "+%" => Some(a.wrapping_add(b) & max),
                    "-%" => Some(a.wrapping_sub(b) & max),
                    "*%" => Some(a.wrapping_mul(b) & max),
                    "<<" | ">>" if b >= u64::from(ty.width) => {
                        return Err(t.error("E15", "constant shift outside word"));
                    }
                    "<<" => Some((a << b) & max),
                    ">>" => Some(a >> b),
                    "|" => Some(a | b),
                    "&" => Some(a & b),
                    "^" => Some(a ^ b),
                    _ => return Err(invalid()),
                };
                value
                    .filter(|v| *v <= max)
                    .ok_or_else(|| t.error("E16", "constant expression overflow"))
            }
            _ => Err(invalid()),
        }
    }

    pub(super) fn value_class(&mut self) -> Result<()> {
        self.expect("value")?;
        self.expect("class")?;
        let name = self.name()?;
        self.unique(name)?;
        if matches!(name.text, "code" | "raw") {
            return Err(name.error("E91", "reserved intrinsic name"));
        }
        self.expect("(")?;
        let member = if self.accept("val")? {
            let t = self.name()?;
            self.expect(":")?;
            t.text
        } else {
            "value"
        };
        let width = self.width()?;
        self.expect(")")?;
        let (low, high) = if self.accept("in")? {
            let a = self.nat()?;
            self.expect("..")?;
            let inclusive = self.accept("=")?;
            let b = self.nat()?;
            (a, b.checked_sub(u64::from(!inclusive)))
        } else {
            (0, Some(mask(width)))
        };
        self.expect(";")?;
        let high = high
            .filter(|b| low <= *b && *b <= mask(width))
            .ok_or_else(|| name.error("E91", "invalid value class range"))?;
        self.domains.insert(name.text, self.definitions.len());
        self.definitions.push(Domain {
            address: false,
            at: name,
            name: name.text,
            width,
            variants: BTreeMap::new(),
            value: Some(ValueClass { member, low, high }),
        });
        Ok(())
    }

    pub(super) fn enumeration(&mut self) -> Result<()> {
        let address = self.take()?.text == "address";
        let name = self.name()?;
        self.unique(name)?;
        self.expect(":")?;
        let width = self.width()?;
        if address {
            self.expect(";")?;
            self.domains.insert(name.text, self.definitions.len());
            self.definitions.push(Domain {
                value: None,
                address,
                at: name,
                name: name.text,
                width,
                variants: BTreeMap::new(),
            });
            return Ok(());
        }
        self.expect("{")?;
        let mut variants = BTreeMap::new();
        let mut used = BTreeMap::new();
        while !self.accept("}")? {
            let key = self.name()?;
            if let Some(v) = variants.get(key.text) {
                return Err(key
                    .error("E52", "duplicate variant")
                    .note(used[v], "first declaration"));
            }
            self.expect("=")?;
            let id = self.expr(1, 0)?;
            let value = self.eval(id, Type::scalar(width, None), 0)?;
            if let Some(first) = used.insert(value, key) {
                return Err(key
                    .error("E52", format!("duplicate discriminant {value}"))
                    .note(first, "value already assigned"));
            }
            variants.insert(key.text, value);
            self.separator()?;
        }
        if variants.is_empty() {
            return Err(name.error("E52", "empty domain"));
        }
        self.domains.insert(name.text, self.definitions.len());
        self.definitions.push(Domain {
            value: None,
            address,
            at: name,
            name: name.text,
            width,
            variants,
        });
        Ok(())
    }

    pub(super) fn record(&mut self) -> Result<()> {
        self.take()?;
        let name = self.name()?;
        self.unique(name)?;
        let layout = if self.current.text == "layout" {
            let at = self.take()?;
            self.expect("(")?;
            self.expect("size")?;
            self.expect("=")?;
            let bytes = self.nat()?;
            self.expect(",")?;
            self.expect("align")?;
            self.expect("=")?;
            let alignment = self.nat()?;
            self.accept(",")?;
            self.expect(")")?;
            if !(1..=4096).contains(&bytes)
                || !matches!(alignment, 4 | 8 | 16 | 32 | 64)
                || !bytes.is_multiple_of(alignment)
            {
                return Err(at.error("E56", "invalid fixed size or alignment"));
            }
            Some((at, bytes, alignment))
        } else {
            None
        };
        self.expect("{")?;
        let mut fields = Vec::new();
        let mut names = BTreeMap::new();
        let mut padding = Vec::new();
        let mut offset: usize = 0;
        let mut alignment = 4;
        while !self.accept("}")? {
            let key = self.name()?;
            if let Some(first) = names.insert(key.text, key) {
                return Err(key
                    .error("E50", "duplicate record field")
                    .note(first, "first declaration"));
            }
            if key.text == "_" || fields.len() >= 64 {
                return Err(key.error("E50", "expected 1..64 distinct named fields"));
            }
            self.expect(":")?;
            let ty = self.scalar()?;
            if ty.width == 1 {
                return Err(key.error(
                    "E04",
                    "bool is a scalar, use an explicit word for stored flags",
                ));
            }
            alignment = alignment.max(ty.width / 8);
            let size = usize::from(ty.width / 8);
            let next = if let Some((at, total, align)) = layout {
                if !self.accept("at")? {
                    return Err(key.error("E56", "fixed fields require at OFFSET"));
                }
                let position = self.current;
                let start = self.nat()?;
                let bytes = size as u64;
                if align < bytes
                    || start < offset as u64
                    || !start.is_multiple_of(bytes)
                    || start.checked_add(bytes).is_none_or(|n| n > total)
                {
                    return Err(position
                        .error("E57", "overlapping, unaligned or misplaced field")
                        .note(at, "fixed layout declared here"));
                }
                start as usize
            } else {
                if self.current.text == "at" {
                    return Err(self
                        .current
                        .error("E56", "offsets require an explicit layout"));
                }
                offset.next_multiple_of(size)
            };
            padding.extend((offset..next).step_by(4));
            fields.push(Member {
                name: key.text,
                ty,
                offset: next,
            });
            offset = next + size;
            self.separator()?;
        }
        if fields.is_empty() {
            return Err(name.error("E50", "empty record"));
        }
        if let Some((_, total, _)) = layout {
            padding.extend((offset..total as usize).step_by(4));
        } else if !offset.is_multiple_of(usize::from(alignment)) {
            padding.push(offset);
        }
        self.layouts.insert(name.text, self.records.len());
        self.records.push(Record {
            at: name,
            fields,
            // Alignment can be 64 bytes even for a single u32 word. Keep
            // field access widths independent of aggregate placement.
            word_width: alignment * 8,
            alignment: layout.map_or(alignment, |(_, _, a)| a as u8),
            bytes: layout.map_or_else(
                || offset.next_multiple_of(usize::from(alignment)),
                |(_, size, _)| size as usize,
            ),
            padding,
        });
        Ok(())
    }

    pub(super) fn resource_type(&mut self, kind: Kind) -> Result<Type> {
        let layout = self.take()?;
        let index = self.layouts[layout.text];
        let rec = &self.records[index];
        Ok(Type {
            mode: Mode::Plain,
            kind,
            width: rec.word_width,
            count: rec.fields.len() as u32,
            record: Some(index),
            domain: None,
            block: false,
            buffer: false,
        })
    }

    pub(super) fn member(&mut self, base: Token<'s>) -> Result<u64> {
        self.member_at(base, false)
    }

    pub(super) fn member_at(&mut self, base: Token<'s>, block: bool) -> Result<u64> {
        self.expect(".")?;
        let field = self.name()?;
        if self
            .params
            .get(base.text)
            .is_some_and(|ty| ty.block != block)
        {
            return Err(field.error("E51", "select the record index before its field"));
        }
        let layout = self
            .params
            .get(base.text)
            .and_then(|ty| ty.record)
            .ok_or_else(|| field.error("E51", "expected a record"))?;
        let fields = &self.records[layout].fields;
        fields
            .iter()
            .position(|f| f.name == field.text)
            .map(|i| i as u64)
            .ok_or_else(|| {
                let at = self.records[layout].at;
                field
                    .error("E51", format!("unknown field {}.{}", at.text, field.text))
                    .note(
                        at,
                        format!(
                            "fields: {}",
                            fields.iter().map(|f| f.name).collect::<Vec<_>>().join(", ")
                        ),
                    )
                    .suggest(field.text, fields.iter().map(|f| f.name))
            })
    }

    pub(super) fn indexed(&mut self, base: Token<'s>) -> Result<()> {
        if self.params.get(base.text).and_then(|t| t.record).is_some() {
            return Err(base.error("E51", "select a named record field"));
        }
        self.expect("[")
    }

    pub(super) fn status(&mut self) -> Result<u64> {
        let tag = self.take()?;
        let (value, ty) = if matches!(tag.text, "true" | "false") {
            (u64::from(tag.text == "true"), Type::scalar(1, None))
        } else if self.domains.contains_key(tag.text) {
            self.variant(tag)?
        } else if let Some(&entry) = self.constants.get(tag.text) {
            entry
        } else {
            if self.result.width == 1 {
                return Err(tag.error("E12", "a boolean success status must be true or false"));
            }
            if numeric::signed(self.result.domain) {
                let n = if tag.text == "-" {
                    self.take()?.number()?
                } else {
                    tag.number()?
                };
                return numeric::literal(tag, n, self.result.width)
                    .ok_or_else(|| tag.error("E10", "success code exceeds result type"));
            }
            if self.result.domain.is_some() && tag.text.as_bytes()[0].is_ascii_digit() {
                return Err(tag.error("E55", "expected a named status"));
            }
            return tag.number();
        };
        if ty.domain != self.result.domain {
            return Err(tag.error("E55", "wrong status domain"));
        }
        if ty.width != self.result.width {
            return Err(tag.error("E12", "wrong status width"));
        }
        Ok(value)
    }
}
