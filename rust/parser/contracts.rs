//! Expand explicit postcondition families with their own finite budget.
//! A family never generates executable iterations or collects facts from a body.
use super::*;

impl<'s> Parser<'s> {
    fn family_start(&self) -> Result<bool> {
        if self.in_pre || self.current.text != "all" {
            return Ok(false);
        }
        let mut peek = self.lexer.clone();
        let name = peek.next_token()?.text;
        Ok(name != "is"
            && name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && peek.next_token()?.text == "in")
    }

    pub(super) fn contract_item(
        &mut self,
        clauses: &mut Vec<Id>,
        families: &mut BTreeMap<usize, (&'s str, u64)>,
    ) -> Result<()> {
        if !self.family_start()? {
            clauses.push(self.expr(1, 0)?);
            return Ok(());
        }
        let at = self.take()?;
        let binder = self.name()?;
        self.unique(binder)?;
        if self.params.contains_key(binder.text)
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
            let mut term = self.expr(1, 0)?;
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
