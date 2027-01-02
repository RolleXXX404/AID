//! Expand finite ranges before checking. Replay tokens instead of copying
//! typed AST IDs, so each iteration retains independent scopes and widths.
use super::*;

const LIMIT_NAMES: [&str; 8] = [
    "$limit0", "$limit1", "$limit2", "$limit3", "$limit4", "$limit5", "$limit6", "$limit7",
];
const WALK_NAMES: [&str; 8] = [
    "$walk0", "$walk1", "$walk2", "$walk3", "$walk4", "$walk5", "$walk6", "$walk7",
];
const BOUND_NAMES: [&str; 8] = [
    "$bound0", "$bound1", "$bound2", "$bound3", "$bound4", "$bound5", "$bound6", "$bound7",
];

impl<'s> Parser<'s> {
    fn loop_test(&mut self, limit: Token<'s>, op: &'static str, k: u64) -> Id {
        let lhs = self.push(limit, Expr::Name);
        let rhs = self.push(limit, Expr::Literal(k));
        self.push(Token { text: op, ..limit }, Expr::Binary(lhs, rhs))
    }

    pub(super) fn iterations(&mut self, at: Token<'s>, depth: usize) -> Result<Stmt<'s>> {
        let index = self.variable()?;
        let second = if self.accept(",")? {
            Some(self.variable()?)
        } else {
            None
        };
        self.expect("in")?;
        if matches!(self.current.text, "chunks" | "chunks_mut") || second.is_some() {
            return self.chunks(at, depth, index, second);
        }
        let start = self.nat()?;
        self.expect("..")?;
        let end = self.expr(1, 0)?;
        let dynamic = self.accept("limit")?;
        let stop = if dynamic {
            self.nat()?
        } else {
            match self.exprs[end].kind {
                Expr::Literal(v) => {
                    if self.exprs[end].at.text == "-" && v != 0 {
                        return Err(at.error("E80", "negative loop bound"));
                    }
                    if let Some(parent) = self.exprs[end].induction {
                        self.static_indices.insert(parent.name);
                    }
                    v
                }
                Expr::Constant(_, ty) if ty.width == 1 => {
                    return Err(self.exprs[end]
                        .at
                        .error("E55", "a boolean constant is not a loop bound"));
                }
                Expr::Constant(v, ty) if ty.unsigned() => v,
                _ => return Err(at.error("E80", "dynamic upper bound requires limit N")),
            }
        };
        if self.current.text == "invariant" {
            let maximum = crate::cost::limit(self.compute);
            if start != 0 || stop > maximum {
                return Err(at.error(
                    "E80",
                    format!("an invariant needs a zero-based range with limit at most {maximum}, got {start}..{stop}"),
                ));
            }
            return self.induction(at, depth, index, stop as u32, dynamic.then_some(end));
        }
        let count = stop
            .checked_sub(start)
            .filter(|n| *n <= 256)
            .ok_or_else(|| at.error("E80", "expected an ordered range of at most 256 iterations"))?
            as usize;
        if self.indices.len() + self.retry_depth + self.walk_depth >= LIMIT_NAMES.len()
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
    fn induction(
        &mut self,
        at: Token<'s>,
        depth: usize,
        index: Token<'s>,
        count: u32,
        end: Option<Id>,
    ) -> Result<Stmt<'s>> {
        if self.indices.len() + self.walk_depth + self.retry_depth >= BOUND_NAMES.len() {
            return Err(at.error("E81", "loop nesting exceeds 8"));
        }
        let marker = self.take()?;
        if index.text == "result" {
            return Err(index.error("E11", "result cannot be the induction variable"));
        }
        self.expect("[")?;
        self.in_post = true;
        self.in_pre = false;
        self.induction_limit = Some((index.text, count));
        let clauses = self.list("]", |p| p.expr(1, 0))?;
        self.induction_limit = None;
        self.in_post = false;
        if clauses.is_empty() {
            return Err(marker.error("E70", "empty loop invariant"));
        }
        self.walk_depth += 1;
        let body = self.block(depth)?;
        self.walk_depth -= 1;
        let mut statements = Vec::new();
        let mut bound = None;
        if let Some(value) = end {
            let limit = Token {
                text: BOUND_NAMES[self.walk_depth],
                ..at
            };
            bound = Some(limit);
            statements.push(Statement {
                at,
                kind: Stmt::Let {
                    mutable: false,
                    name: limit,
                    annotation: None,
                    value,
                },
            });
            let check = if self.accept("else")? {
                let test = self.loop_test(limit, "<=", u64::from(count));
                Stmt::Guard(test, self.failure(depth)?)
            } else {
                Stmt::Limit(limit, u64::from(count))
            };
            statements.push(Statement { at, kind: check });
        }
        statements.push(Statement {
            at,
            kind: Stmt::Walk {
                index,
                count,
                body,
                contract: Some(Box::new(LoopContract { bound, clauses })),
            },
        });
        Ok(Stmt::Scope {
            borrow: None,
            index: None,
            body: statements,
            discard: false,
        })
    }

    fn chunks(
        &mut self,
        at: Token<'s>,
        depth: usize,
        first: Token<'s>,
        second: Option<Token<'s>>,
    ) -> Result<Stmt<'s>> {
        let marker = self.take()?;
        let text = match marker.text {
            "chunks" => "slice",
            "chunks_mut" => "slice_mut",
            _ => return Err(marker.error("E80", "expected chunks or chunks_mut")),
        };
        if self.indices.len() + self.retry_depth + self.walk_depth >= WALK_NAMES.len() {
            return Err(at.error("E81", "loop nesting exceeds 8"));
        }
        self.expect("(")?;
        let source = self.expr(1, 0)?;
        self.expect(",")?;
        let length = self.expr(1, 0)?;
        self.expect(")")?;
        let index = if second.is_some() {
            first
        } else {
            Token {
                text: WALK_NAMES[self.walk_depth],
                ..at
            }
        };
        let name = second.unwrap_or(first);
        let slice = Token { text, ..marker };
        let source = self.declare_slice(slice, name, source, length)?;
        let (root, view) = self.slices[name.text];
        let parent = self.params[root];
        if !parent.buffer {
            return Err(source.error("E94", "chunks needs a buffer"));
        }
        let count = parent.count / view.count;
        let maximum = crate::cost::limit(self.compute);
        let tail = parent.count % view.count;
        if tail != 0 || !(1..=maximum).contains(&u64::from(count)) {
            return Err(marker.error("E80", format!("expected 1..{maximum} complete chunks without a tail, got {count} and {tail} remaining")));
        }
        let counter = self.push(index, Expr::Name);
        let size = self.push(self.exprs[length].at, Expr::Literal(u64::from(view.count)));
        let offset = self.push(
            Token {
                text: "*",
                ..marker
            },
            Expr::Binary(counter, size),
        );
        let part = Slice {
            source,
            name,
            offset,
            failure: None,
        };
        self.walk_depth += 1;
        let mut body = self.block(depth)?;
        self.walk_depth -= 1;
        body.insert(
            0,
            Statement {
                at: slice,
                kind: Stmt::Slice(Box::new(part)),
            },
        );
        Ok(Stmt::Walk {
            index,
            count,
            body,
            contract: None,
        })
    }

    pub(super) fn retry(&mut self, at: Token<'s>, depth: usize) -> Result<Stmt<'s>> {
        if self.indices.len() + self.retry_depth + self.walk_depth >= LIMIT_NAMES.len() {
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
            let condition = self.condition(0)?;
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
