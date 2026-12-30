//! Expand explicit postcondition families with their own finite budget.
//! A family never generates executable iterations or collects facts from a body.
use super::*;

impl<'s> Parser<'s> {
    pub(super) fn family_start(&self) -> Result<bool> {
        if self.in_pre || self.current.text != "all" {
            return Ok(false);
        }
        let mut peek = self.lexer.clone();
        let name = peek.next_token()?.text;
        Ok(name != "is"
            && name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && peek.next_token()?.text == "in")
    }

    fn family_binder(&mut self) -> Result<Token<'s>> {
        let binder = self.name()?;
        self.unique(binder)?;
        if self.params.contains_key(binder.text)
            || self.indices.contains_key(binder.text)
            || matches!(
                binder.text,
                "result"
                    | "old"
                    | "reads"
                    | "observed"
                    | "before"
                    | "code"
                    | "raw"
                    | "when"
                    | "all"
                    | "in"
                    | "published"
                    | "cancelled"
                    | "consumed"
                    | "retained"
            )
        {
            return Err(binder.error(
                "E11",
                "postcondition index shadows a parameter or intrinsic",
            ));
        }
        self.expect("in")?;
        Ok(binder)
    }

    fn has_family_limit(&self) -> Result<bool> {
        let mut peek = self.lexer.clone();
        let (mut first, mut second) = ("", "");
        loop {
            let t = peek.next_token()?.text;
            if matches!(t, "{" | "}" | ";" | "<eof>") {
                return Ok(t == "{" && first == "limit");
            }
            (first, second) = (second, t);
        }
    }

    pub(super) fn prefix(&mut self, depth: usize) -> Result<Id> {
        let at = self.take()?;
        if !self.contract_list && self.induction_limit.is_none() {
            return Err(at.error("E70", "put symbolic all in an ensures or invariant list"));
        }
        if self.parsing_prefix {
            return Err(at.error("E70", "nested symbolic ranges are unavailable"));
        }
        self.parsing_prefix = true;
        let binder = self.family_binder()?;
        if self.nat()? != 0 {
            return Err(at.error("E80", "symbolic all requires a zero lower bound"));
        }
        self.expect("..")?;
        let bound = self.expr(1, depth)?;
        let maximum = if self.accept("limit")? {
            self.nat()?
        } else if let Some((index, maximum)) = self.induction_limit
            && matches!(self.exprs[bound].kind, Expr::Name)
            && self.exprs[bound].at.text == index
        {
            u64::from(maximum)
        } else {
            return Err(at.error(
                "E80",
                "symbolic all needs a limit or the current loop counter",
            ));
        };
        if maximum > 65536 {
            return Err(at.error("E80", "symbolic all limit exceeds 65536"));
        }
        self.expect("{")?;
        let predicate = self.expr(1, depth)?;
        self.expect("}")?;
        self.parsing_prefix = false;
        Ok(self.push(
            at,
            Expr::Prefix(Box::new(Prefix {
                binder,
                bound,
                maximum: maximum as u32,
                predicate,
            })),
        ))
    }

    pub(super) fn contract_item(
        &mut self,
        clauses: &mut Vec<Id>,
        families: &mut BTreeMap<usize, (&'s str, u64)>,
    ) -> Result<()> {
        if !self.family_start()? || self.has_family_limit()? {
            clauses.push(self.expr(1, 0)?);
            return Ok(());
        }
        let at = self.take()?;
        let binder = self.family_binder()?;
        let lower = self.nat()?;
        let start = self.displaced_index(lower)?;
        self.expect("..")?;
        let upper = self.nat()?;
        let end = self.displaced_index(upper)?;
        if start > end || end > 256 {
            return Err(at.error("E80", "expected 0 <= start <= end <= 256 for all"));
        }
        let count = (end - start).max(1);
        self.family_budget = self
            .family_budget
            .checked_sub(count as usize)
            .ok_or_else(|| at.error("E81", "postcondition expansion exceeds 4096 items"))?;
        let saved = self.lexer.clone();
        let first = self.current;
        for i in start..start + count {
            self.lexer = saved.clone();
            self.current = first;
            self.indices.insert(binder.text, i);
            self.expect("{")?;
            self.expanding_family = true;
            let mut term = self.expr(1, 0)?;
            self.expanding_family = false;
            self.expect("}")?;
            self.indices.remove(binder.text);
            if start == end {
                // Check the template once behind a permanently false premise.
                let zero = self.push(at, Expr::Literal(0));
                let one = self.push(at, Expr::Literal(1));
                let never = self.push(Token { text: "==", ..at }, Expr::Binary(zero, one));
                term = self.push(Token { text: "=>", ..at }, Expr::Binary(never, term));
            } else {
                families.insert(clauses.len() + 1, (binder.text, i));
            }
            clauses.push(term);
        }
        Ok(())
    }
}
