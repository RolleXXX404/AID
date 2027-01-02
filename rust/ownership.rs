//! An ownership ledger belongs to one control-flow path. A name can refer to
//! an object only while it is the holder or a live lexical borrow.
use crate::Result;
use crate::ast::{Kind, Mode, Procedure, Type};
use crate::lexer::Token;
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub struct Rights<'s> {
    owners: BTreeMap<&'s str, Option<&'s str>>,
    borrows: Vec<(&'s str, Token<'s>, bool)>,
    changed: BTreeMap<&'s str, Token<'s>>,
    regions: BTreeMap<&'s str, (&'s str, bool, u64, u64)>,
}

impl<'s> Rights<'s> {
    pub fn compatible(&self, other: &Self) -> bool {
        self.owners == other.owners
            && self.regions == other.regions
            && self.borrows.len() == other.borrows.len()
            && self
                .borrows
                .iter()
                .zip(&other.borrows)
                .all(|((a, b, c), (x, y, z))| a == x && b.text == y.text && c == z)
    }

    pub fn access(&self, proc: &Procedure<'s>, name: Token<'s>, mode: &str) -> Result<Token<'s>> {
        self.range_access(proc, name, mode, None)
    }

    pub(crate) fn range_access(
        &self,
        proc: &Procedure<'s>,
        name: Token<'s>,
        mode: &str,
        span: Option<(u64, u64)>,
    ) -> Result<Token<'s>> {
        let root = proc.root(name.text);
        if proc.slices.contains_key(root) && !self.regions.contains_key(root) {
            return Err(name.error("E94", "slice lifetime has ended"));
        }
        for (&alias, &(parent, exclusive, lower, upper)) in &self.regions {
            if parent != root || !exclusive && matches!(mode, "read" | "loan") {
                continue;
            }
            if span.is_some_and(|(lo, hi)| hi <= lower || upper <= lo) {
                continue;
            }
            return Err(name
                .error(
                    "E95",
                    format!("{mode} may overlap slice {alias} of {parent}"),
                )
                .note(self.changed[alias], "slice starts here"));
        }
        let owner = self.owners.get(root).copied().unwrap_or(Some(root));
        if owner != Some(name.text) && !self.borrows.iter().any(|(_, t, _)| t.text == name.text) {
            let mut err = name.error("E94", format!("{} is no longer available", name.text));
            if let Some(&t) = self.changed.get(root) {
                err = err.note(t, "last change of ownership here");
            }
            return Err(err);
        }
        for &(key, alias, exclusive) in &self.borrows {
            if root != key {
                continue;
            }
            if !exclusive && matches!(mode, "read" | "loan") {
                continue;
            }
            if exclusive && name.text == alias.text && matches!(mode, "read" | "write" | "stage") {
                continue;
            }
            return Err(name
                .error("E95", format!("{mode} conflicts with borrow of {root}"))
                .note(alias, "borrow begins here"));
        }
        Ok(Token { text: root, ..name })
    }

    pub fn region(
        &mut self,
        proc: &Procedure<'s>,
        source: Token<'s>,
        name: Token<'s>,
        low: u64,
        high: u64,
    ) -> Result<()> {
        if self.regions.contains_key(name.text) {
            return Err(source.error("E11", "duplicate live slice binding"));
        }
        let (root, ty) = proc.slices[name.text];
        let end = high + u64::from(ty.count);
        self.range_access(
            proc,
            source,
            if ty.writable() { "write" } else { "loan" },
            Some((low, end)),
        )?;
        self.regions
            .insert(name.text, (root, ty.writable(), low, end));
        self.changed.insert(name.text, source);
        Ok(())
    }

    pub fn live_region(&self, name: &str) -> bool {
        self.regions.contains_key(name)
    }

    pub fn change(
        &mut self,
        proc: &Procedure<'s>,
        resources: &BTreeMap<&'s str, Type>,
        source: Token<'s>,
        destination: Option<Token<'s>>,
        mode: &str,
    ) -> Result<()> {
        let root = self.access(proc, source, mode)?.text;
        let ty = resources
            .get(root)
            .filter(|ty| matches!(ty.kind, Kind::View | Kind::Receipt | Kind::Slot))
            .ok_or_else(|| source.error("E94", "expected an object, slot or receipt"))?;
        if mode == "drop" {
            if source.text == root && self.regions.remove(root).is_some() {
                return Ok(());
            }
            if ty.kind != Kind::View || ty.mode != Mode::Own {
                return Err(source.error("E96", "only an owned memory object may be dropped"));
            }
            self.owners.insert(root, None);
            self.changed.insert(root, source);
            return Ok(());
        }
        let dest = destination.expect("resource destination");
        if self.owners.values().any(|&v| v == Some(dest.text))
            || source.text == dest.text
            || self.borrows.iter().any(|(_, t, _)| t.text == dest.text)
        {
            return Err(source.error("E95", "resource binding conflict"));
        }
        match mode {
            "move" => {
                if ty.kind == Kind::View && ty.mode != Mode::Own {
                    return Err(source.error("E94", "a borrowed object cannot be moved"));
                }
                self.owners.insert(root, Some(dest.text));
                self.changed.insert(root, source);
            }
            "loan" if ty.kind == Kind::Slot => {
                return Err(source.error("E95", "cannot read an unpublished slot"));
            }
            "edit" if ty.kind != Kind::Slot && !ty.writable() => {
                return Err(source.error("E95", "exclusive borrow needs a writable object"));
            }
            "edit" | "loan" => self.borrows.push((root, dest, mode == "edit")),
            _ => unreachable!(),
        }
        Ok(())
    }

    pub fn end(&mut self) {
        self.borrows.pop().expect("borrowed scope");
    }

    pub fn complete(&self, proc: &Procedure<'s>, at: Token<'s>) -> Result<()> {
        for &(key, ty) in &proc.params {
            if ty.kind == Kind::View
                && ty.mode == Mode::Own
                && self.owners.get(key.text) != Some(&None)
            {
                return Err(at
                    .error("E96", format!("live owned object {} on exit", key.text))
                    .note(key, "ownership received here"));
            }
        }
        Ok(())
    }
}
