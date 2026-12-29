//! Expand finite ranges before checking. Replay tokens instead of copying
//! typed AST IDs, so each iteration retains independent scopes and widths.
use super::*;

const LIMIT_NAMES: [&str; 8] = [
    "$limit0", "$limit1", "$limit2", "$limit3", "$limit4", "$limit5", "$limit6", "$limit7",
];

impl<'s> Parser<'s> {
    fn loop_test(&mut self, limit: Token<'s>, op: &'static str, k: u64) -> Id {
        let lhs = self.push(limit, Expr::Name);
        let rhs = self.push(limit, Expr::Literal(k));
        self.push(Token { text: op, ..limit }, Expr::Binary(lhs, rhs))
    }

    pub(super) fn iterations(&mut self, at: Token<'s>, depth: usize) -> Result<Stmt<'s>> {
        let index = self.variable()?;
        self.expect("in")?;
        let start = self.nat()?;
        self.expect("..")?;
        let end = self.expr(1, 0)?;
        let dynamic = self.accept("limit")?;
        let stop = if dynamic {
            self.nat()?
        } else {
            match self.exprs[end].kind {
                Expr::Literal(v) => {
                    if let Some(parent) = self.exprs[end].induction {
                        self.static_indices.insert(parent.name);
                    }
                    v
                }
                Expr::Constant(v, ty) if ty.domain.is_none() => v,
                _ => return Err(at.error("E80", "dynamic upper bound requires limit N")),
            }
        };
        let count = stop
            .checked_sub(start)
            .filter(|n| *n <= 256)
            .ok_or_else(|| at.error("E80", "expected an ordered range of at most 256 iterations"))?
            as usize;
        if self.indices.len() + self.retry_depth >= LIMIT_NAMES.len()
            || self.remaining < count.max(1)
        {
            return Err(at.error("E81", "loop expansion exceeds depth 8 or 4096 iterations"));
        }
        self.remaining -= count.max(1);
        let limit = Token {
            text: LIMIT_NAMES[self.indices.len()],
            ..at
        };
        let marker = self.current;
        let saved = self.lexer.clone();
        let mut iterations = Vec::new();
        let stages = self.stage_count;
        for j in 0..count.max(1) {
            self.current = marker;
            self.lexer = saved.clone();
            let i = start + j as u64;
            self.indices.insert(index.text, i);
            let block = self.block(depth)?;
            self.indices.remove(index.text);
            let scope = Statement {
                at,
                kind: Stmt::Scope {
                    borrow: None,
                    index: None,
                    body: block,
                    discard: count == 0,
                },
            };
            if dynamic && count > 0 {
                let condition = self.loop_test(limit, ">", i);
                iterations.push(Statement {
                    at,
                    kind: Stmt::If(condition, vec![scope], vec![]),
                });
            } else {
                iterations.push(scope);
            }
        }
        let specialized = self.static_indices.remove(index.text);
        let expandable_only = specialized || self.stage_count != stages;
        let mut body = Vec::new();
        if dynamic {
            body.push(Statement {
                at,
                kind: Stmt::Let {
                    mutable: false,
                    name: limit,
                    annotation: None,
                    value: end,
                },
            });
            let check = if self.accept("else")? {
                let condition = self.loop_test(limit, "<=", stop);
                Stmt::Guard(condition, self.failure(depth)?)
            } else {
                Stmt::Limit(limit, stop)
            };
            body.push(Statement { at, kind: check });
        }
        body.extend(iterations);
        Ok(Stmt::Scope {
            borrow: None,
            index: Some(Induction {
                index,
                start,
                dynamic,
                expandable_only,
            }),
            body,
            discard: false,
        })
    }
}

impl<'s> Parser<'s> {
    pub(super) fn retry(&mut self, at: Token<'s>, depth: usize) -> Result<Stmt<'s>> {
        if self.indices.len() + self.retry_depth >= LIMIT_NAMES.len() {
            return Err(at.error("E81", "loop nesting exceeds 8"));
        }
        self.retry_depth += 1;
        let mut limit = if self.accept("limit")? {
            Some(self.nat()?)
        } else {
            None
        };
        let marker = self.current;
        let saved = self.lexer.clone();
        let mut attempts = Vec::new();
        let stages = self.stage_count;
        let mut continuation = None;
        loop {
            self.current = marker;
            self.lexer = saved.clone();
            let body = self.block(depth)?;
            let test = self.current;
            self.expect("when")?;
            let condition = self.expr(1, 0)?;
            attempts.push(Attempt {
                body,
                test,
                condition,
            });
            if attempts.len() == 1 {
                if limit.is_none() && self.accept("limit")? {
                    limit = Some(self.nat()?);
                }
                let bound = limit
                    .filter(|n| (1..=256).contains(n))
                    .ok_or_else(|| at.error("E99", "do needs one limit in 1..256"))?;
                self.remaining = self
                    .remaining
                    .checked_sub(bound as usize)
                    .ok_or_else(|| at.error("E81", "loop expansion exceeds 4096 iterations"))?;
                continuation = Some((self.current, self.lexer.clone()));
            }
            if Some(attempts.len() as u64) == limit {
                break;
            }
        }
        (self.current, self.lexer) = continuation.expect("at least one attempt");
        self.retry_depth -= 1;
        if self.current.text != "exhausted" {
            return Err(self
                .current
                .error("E99", "expected exhausted with a terminating failure path"));
        }
        Ok(Stmt::Retry {
            attempts,
            staged: self.stage_count != stages,
            exhausted: self.take()?,
            failure: self.failure(depth)?,
        })
    }
}
