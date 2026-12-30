// Keep the large temporaries of each independent instruction out of
// the recursive statement frame. Block and expression depth can both
// reach the language limit in the same debug build.
use super::*;

impl<'s> Parser<'s> {
    pub(super) fn statement_head(&mut self) -> Result<Token<'s>> {
        let mut at = self.take()?;
        if self.current.text == ":"
            && !reserved(at.text)
            && at
                .text
                .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        {
            self.expect(":")?;
            if !matches!(self.current.text, "for" | "do") {
                return Err(self
                    .current
                    .error("E80", "a loop label must precede for or do"));
            }
            self.unique(at)?;
            if self.params.contains_key(at.text)
                || self.finishes.contains_key(at.text)
                || self
                    .loop_labels
                    .get(at.text)
                    .is_some_and(|t| (t.line, t.column) != (self.current.line, self.current.column))
            {
                return Err(at.error("E11", "duplicate or shadowed loop label"));
            }
            self.loop_labels.insert(at.text, self.current);
            at = self.take()?;
            if at.text == "do" && !matches!(self.current.text, "{" | "limit") {
                return Err(self.current.error("E80", "expected retry loop after label"));
            }
        }
        Ok(at)
    }
    pub(super) fn store_statement(&mut self, at: Token<'s>) -> Result<Stmt<'s>> {
        let slot = if matches!(at.text, "stage" | "store") {
            self.name()?
        } else {
            at
        };
        let member = self.current.text == ".";
        let block = self
            .params
            .get(slot.text)
            .copied()
            .filter(|ty| ty.block && at.text != "stage");
        let mut projection = None;
        let mut induction = None;
        let index = if member {
            self.member(slot)?
        } else {
            if block.is_some() {
                self.expect("[")?;
            } else {
                self.indexed(slot)?;
            }
            let key = if at.text != "stage" && self.indices.contains_key(self.current.text) {
                let name = self.take()?.text;
                let origin = self.indices[name];
                induction = Some(IndexUse { name, origin });
                self.displaced_index(origin)?
            } else {
                self.nat()?
            };
            self.expect("]")?;
            if let Some(ty) = block {
                if self.current.text != "." {
                    return Err(
                        slot.error("E51", "a block store needs an indexed record and a field")
                    );
                }
                let column = self.member_at(slot, true)?;
                if key >= u64::from(ty.count) {
                    return Err(at.error("E24", "store outside record block"));
                }
                projection = Some((key, column));
                let n = self.records[ty.record.expect("record block")].fields.len() as u64;
                key * n + column
            } else {
                key
            }
        };
        let update = if at.text != "stage"
            && matches!(
                self.current.text,
                "+" | "-" | "*" | "/" | "%" | "+%" | "-%" | "*%" | "&" | "|" | "^" | "<<" | ">>"
            ) {
            Some(self.take()?)
        } else {
            None
        };
        self.expect("=")?;
        let mut value = self.expr(1, 0)?;
        if let Some(operator) = update {
            let lhs = if member {
                self.push(slot, Expr::Member(index))
            } else if let Some((row, column)) = projection {
                let k = self.push(slot, Expr::Literal(row));
                self.exprs[k].induction = induction;
                self.push(slot, Expr::RowField(k, column))
            } else {
                let k = self.push(slot, Expr::Literal(index));
                self.exprs[k].induction = induction;
                self.push(slot, Expr::Index(k))
            };
            value = self.push(operator, Expr::Binary(lhs, value));
        }
        self.expect(";")?;
        Ok(if at.text == "stage" {
            self.stage_count += 1;
            Stmt::Stage { slot, index, value }
        } else {
            Stmt::Store(slot, index, value, induction)
        })
    }
    pub(super) fn finish_statement(&mut self) -> Result<Stmt<'s>> {
        let actions = if self.current.text == "[" {
            self.finish_actions()?
        } else {
            let name = self.name()?;
            let definition = self
                .finishes
                .get_mut(name.text)
                .ok_or_else(|| name.error("E61", "unknown named finish"))?;
            self.finish_words += definition.actions.len();
            if self.finish_words > 131072 {
                return Err(name.error("E81", "named finish expansion exceeds 131072 actions"));
            }
            definition.used = true;
            definition.actions.clone()
        };
        self.expect("->")?;
        let result = self.expr(1, 0)?;
        self.expect(";")?;
        Ok(Stmt::Finish { actions, result })
    }
}
