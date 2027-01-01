//! Exhaustive alternatives. A subject gets one lexical binding, including
//! when the expression producing it is an atomic load or an internal call.
use super::*;

const BINDERS: [&str; 8] = [
    "$when1", "$when2", "$when3", "$when4", "$when5", "$when6", "$when7", "$when8",
];

#[derive(Default)]
struct Patterns<'s> {
    domain: Option<usize>,
    spans: Vec<(i128, i128, Token<'s>)>,
    tests: BTreeSet<(usize, bool)>,
    numeric: bool,
    boolean: bool,
}

impl<'s> Patterns<'s> {
    fn add(
        &mut self,
        t: Token<'s>,
        low: i128,
        high: i128,
        domain: Option<usize>,
        boolean: bool,
    ) -> Result<()> {
        if boolean {
            if self.numeric || !self.tests.is_empty() || self.domain.is_some() {
                return Err(t.error("E92", "cannot mix boolean and other patterns"));
            }
            self.boolean = true;
        } else if let Some(d) = domain {
            if self.boolean
                || self.numeric
                || !self.tests.is_empty()
                || self.domain.is_some_and(|s| s != d)
            {
                return Err(t.error("E92", "cannot mix nominal and numeric patterns"));
            }
            self.domain = domain;
        } else {
            if self.domain.is_some() || self.boolean {
                return Err(t.error("E92", "cannot mix nominal and numeric patterns"));
            }
            self.numeric = true;
        }
        if high < low {
            return Err(t.error("E92", "empty when range"));
        }
        for &(a, b, first) in &self.spans {
            if a <= high && low <= b {
                return Err(t
                    .error("E92", "overlapping when patterns")
                    .note(first, "previous pattern"));
            }
        }
        self.spans.push((low, high, t));
        Ok(())
    }
}

enum Arm<'s> {
    Expression(Id),
    Block(Block<'s>),
}

impl<'s> Parser<'s> {
    pub(super) fn interval_bounds(&mut self, at: Token<'s>) -> Result<(i128, i128)> {
        let endpoint = |p: &mut Self| -> Result<i128> {
            let negative = p.accept("-")?;
            let n = if let Some(&(value, ty)) = p.constants.get(p.current.text)
                && numeric::signed(ty.domain)
            {
                p.take()?;
                numeric::value(value, ty.width)
            } else {
                i128::from(p.nat()?)
            };
            Ok(if negative { -n } else { n })
        };
        let a = endpoint(self)?;
        self.expect("..")?;
        let inclusive = self.accept("=")?;
        let b = endpoint(self)? - i128::from(!inclusive);
        if b < a {
            return Err(at.error("E92", "empty integer interval"));
        }
        Ok((a, b))
    }

    fn pattern(&mut self, patterns: &mut Patterns<'s>, subject: Id, depth: usize) -> Result<Id> {
        let t = self.current;
        if matches!(t.text, "is" | "!") {
            let negative = self.take()?.text == "!";
            if negative {
                self.expect("is")?;
            }
            let ty = self.name()?;
            let &domain = self
                .domains
                .get(ty.text)
                .filter(|&&id| !self.definitions[id].address)
                .ok_or_else(|| ty.error("E93", "expected a value class, enum or error domain"))?;
            if patterns.domain.is_some()
                || patterns.boolean
                || !patterns.tests.insert((domain, negative))
            {
                return Err(ty.error("E92", "mixed or repeated type pattern"));
            }
            return Ok(self.push(t, Expr::Is(subject, domain, negative)));
        }
        if self.accept("in")? {
            let (lo, hi) = self.interval_bounds(t)?;
            patterns.add(t, lo, hi, None, false)?;
            return Ok(self.push(
                t,
                Expr::Interval(Box::new(Interval {
                    value: subject,
                    first: lo,
                    last: hi,
                    negative: false,
                })),
            ));
        }
        let item = self.expr(11, depth)?;
        match self.exprs[item].kind {
            Expr::Literal(v) => {
                let n = if self.exprs[item].at.text == "-" {
                    -i128::from(v)
                } else {
                    i128::from(v)
                };
                patterns.add(t, n, n, None, false)?;
            }
            Expr::Constant(v, ty) if numeric::signed(ty.domain) => {
                let n = numeric::value(v, ty.width);
                patterns.add(t, n, n, None, false)?;
            }
            Expr::Constant(v, ty) => {
                patterns.add(t, v.into(), v.into(), ty.domain, ty.width == 1)?
            }
            _ => return Err(t.error("E92", "expected constant, variant, range or type pattern")),
        }
        Ok(self.push(Token { text: "==", ..t }, Expr::Binary(subject, item)))
    }

    fn choose(&mut self, at: Token<'s>, depth: usize, expression: bool) -> Result<Arm<'s>> {
        if self.when_depth >= BINDERS.len() {
            return Err(at.error("E92", "when nesting exceeds 8"));
        }
        let hidden = Token {
            text: BINDERS[self.when_depth],
            ..at
        };
        self.when_depth += 1;
        let mut binding = None;
        let mut subject = None;
        if self.accept("(")? {
            let name = if self.accept("val")? {
                let name = self.variable()?;
                self.expect("=")?;
                name
            } else {
                hidden
            };
            let value = self.expr(1, depth + 1)?;
            self.expect(")")?;
            subject = Some(
                if name.text == hidden.text && matches!(self.exprs[value].kind, Expr::Name) {
                    value
                } else {
                    self.push(name, Expr::Name)
                },
            );
            binding = Some(Box::new(Binding {
                name,
                hint: None,
                subject: value,
            }));
        }
        self.expect("{")?;
        let mut arms = Vec::new();
        let mut patterns = Patterns::default();
        let mut fallback = false;
        while !self.accept("}")? {
            let start = self.current;
            if fallback || arms.len() >= 32 {
                return Err(start.error("E92", "else must be last, at most 32 arms"));
            }
            let condition = if self.accept("else")? {
                fallback = true;
                None
            } else if let Some(id) = subject {
                let mut test = self.pattern(&mut patterns, id, depth + 1)?;
                while self.current.text == "," {
                    let join = self.take()?;
                    let more = self.pattern(&mut patterns, id, depth + 1)?;
                    if matches!(self.exprs[test].kind, Expr::Is(..))
                        || matches!(self.exprs[more].kind, Expr::Is(..))
                    {
                        return Err(join.error("E92", "type patterns require a separate arm"));
                    }
                    test = self.push(join, Expr::Either(test, more));
                }
                Some(test)
            } else {
                Some(self.condition(depth + 1)?)
            };
            self.expect("->")?;
            let arm = if expression {
                let v = self.parse_expr(1, depth + 1, false)?;
                if matches!(self.current.text, "," | ";") {
                    self.take()?;
                } else if self.current.text != "}" && self.current.line <= start.line {
                    return Err(self
                        .current
                        .error("E92", "separate results with punctuation or a newline"));
                }
                Arm::Expression(v)
            } else {
                let block = self.failure(depth)?;
                if matches!(self.current.text, "," | ";") {
                    self.take()?;
                }
                Arm::Block(block)
            };
            arms.push((start, condition, arm));
        }
        self.when_depth -= 1;
        let exhaustive = if patterns.boolean {
            binding.as_mut().expect("boolean subject").hint = Some(Type::scalar(1, None));
            patterns.spans.len() == 2
        } else if let (Some(b), Some(d)) = (&mut binding, patterns.domain) {
            let def = &self.definitions[d];
            b.hint = Some(Type::scalar(def.width, Some(d)));
            def.value.is_none() && !def.address && def.variants.len() == patterns.spans.len()
        } else {
            false
        };
        if arms.is_empty() || (!fallback && !exhaustive) {
            let mut err = at.error("E92", "non-exhaustive when, add else or all variants");
            if patterns.boolean {
                let missing = if patterns.spans[0].0 == 1 {
                    "false"
                } else {
                    "true"
                };
                return Err(at.error(
                    "E92",
                    format!("non-exhaustive when, add else or cover {missing}"),
                ));
            }
            if let Some(id) = patterns.domain {
                let domain = &self.definitions[id];
                let missing = domain
                    .variants
                    .iter()
                    .filter(|&(_, v)| !patterns.spans.iter().any(|(a, _, _)| *a == i128::from(*v)))
                    .map(|(&n, _)| n)
                    .collect::<Vec<_>>()
                    .join(", ");
                if !missing.is_empty() {
                    err = err.note(domain.at, format!("missing: {missing}"));
                }
            }
            return Err(err);
        }
        let (_, _, mut tail) = arms.pop().expect("nonempty");
        for (start, condition, left) in arms.into_iter().rev() {
            let cond = condition.expect("only the last arm may be else");
            tail = match (left, tail) {
                (Arm::Expression(a), Arm::Expression(b)) => {
                    Arm::Expression(self.push(start, Expr::Select(cond, a, b)))
                }
                (Arm::Block(mut a), Arm::Block(b))
                    if fallback
                        && b.len() == 1
                        && terminal(&b[0])
                        && !a.last().is_some_and(terminal) =>
                {
                    // Executing the fallback ends the procedure. The other
                    // arm can continue directly inside the when scope.
                    a.insert(
                        0,
                        Statement {
                            at: start,
                            kind: Stmt::Guard(cond, b),
                        },
                    );
                    Arm::Block(a)
                }
                (Arm::Block(a), Arm::Block(b)) => Arm::Block(vec![Statement {
                    at: start,
                    kind: Stmt::If(cond, a, b),
                }]),
                _ => unreachable!("one when form"),
            };
        }
        Ok(match tail {
            Arm::Expression(value) => Arm::Expression(self.push(at, Expr::Choice(binding, value))),
            Arm::Block(mut block) => {
                if let Some(b) = binding {
                    block.insert(
                        0,
                        Statement {
                            at,
                            kind: Stmt::Let {
                                mutable: false,
                                name: b.name,
                                annotation: b.hint,
                                value: b.subject,
                            },
                        },
                    );
                }
                Arm::Block(block)
            }
        })
    }

    pub(super) fn when_expression(&mut self, at: Token<'s>, depth: usize) -> Result<Id> {
        let Arm::Expression(id) = self.choose(at, depth, true)? else {
            unreachable!()
        };
        Ok(id)
    }
    pub(super) fn when_statement(&mut self, at: Token<'s>, depth: usize) -> Result<Stmt<'s>> {
        let Arm::Block(body) = self.choose(at, depth, false)? else {
            unreachable!()
        };
        Ok(Stmt::Scope {
            borrow: None,
            index: None,
            body,
            discard: false,
        })
    }
}

fn terminal(stmt: &Statement<'_>) -> bool {
    matches!(stmt.kind, Stmt::Return(_) | Stmt::Finish { .. })
}
