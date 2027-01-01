//! Evidence tied to scalar bindings. Capture tests, never computed operands,
//! memory locations, or a request to repeat an observation.

use super::{MAX_DEPTH, State, comparison, floating, literal};
use crate::ast::{Expr, Expression, Id, single_flag};
use std::collections::BTreeSet;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Fact<'s> {
    subject: &'s str,
    pub(super) condition: Id,
    pub(super) truth: bool,
}

#[derive(Clone)]
pub(super) struct Test<'s> {
    definition: Id,
    // None is an outcome prohibited by a forced literal. No scalar
    // projection can be inherited through this outcome, including aliases.
    pub(super) outcomes: [Option<Rc<Vec<Fact<'s>>>>; 2],
}

pub(super) fn compared(nodes: &[Expression<'_>], id: Id, truth: bool) -> Option<(Id, bool)> {
    let test = &nodes[id];
    let Expr::Binary(x, y) = test.kind else {
        return None;
    };
    if matches!(test.at.text, "==" | "!=") {
        for (arg, constant) in [(x, y), (y, x)] {
            if let Expr::Constant(v, ty) = nodes[constant].kind
                && ty.width == 1
            {
                return Some((arg, truth ^ (test.at.text == "!=") ^ (v == 0)));
            }
        }
    }
    None
}

impl<'s> State<'s> {
    fn scalar_fact(
        &self,
        nodes: &[Expression<'s>],
        condition: Id,
        truth: bool,
    ) -> Option<Fact<'s>> {
        // The entire list remains the fact. patterns::refine rechecks that
        // all alternatives use the same definition before projecting it.
        let mut node = &nodes[condition];
        while let Expr::Either(left, _) = node.kind {
            node = &nodes[left];
        }
        let operand = match &node.kind {
            Expr::Interval(span) => span.value,
            Expr::Is(x, ..) => *x,
            Expr::Binary(x, y) if comparison(node.at.text) => {
                let word = if literal(&nodes[*y]).is_some() {
                    *x
                } else {
                    literal(&nodes[*x])?;
                    *y
                };
                match nodes[word].kind {
                    Expr::Bits { base, .. } => base,
                    Expr::Binary(a, b) if nodes[word].at.text == "&" => {
                        if literal(&nodes[a]).is_some() {
                            b
                        } else {
                            literal(&nodes[b])?;
                            a
                        }
                    }
                    _ => word,
                }
            }
            _ => return None,
        };
        let subject = nodes[operand].at.text;
        if !matches!(nodes[operand].kind, Expr::Name) {
            return None;
        }
        let word = self.scalars.get(subject)?;
        (word.w != 1 && !floating(word.domain)).then_some(Fact {
            subject,
            condition,
            truth,
        })
    }

    pub(super) fn consequences(
        &self,
        nodes: &[Expression<'s>],
        id: Id,
        positive: bool,
    ) -> Option<Vec<Fact<'s>>> {
        let mut todo = vec![(id, positive, None::<usize>)];
        // A binder is visible only in its tree, not in its own subject.
        // The parent link also separates identical names in sibling choices.
        let mut bindings: Vec<(&str, Id, Option<usize>)> = Vec::new();
        let mut expanded = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut result = Vec::new();
        'walk: while let Some((id, truth, scope)) = todo.pop() {
            let node = &nodes[id];
            match node.kind {
                Expr::Not(x) => todo.push((x, !truth, scope)),
                Expr::Constant(v, ty) if ty.width == 1 && v != u64::from(truth) => return None,
                Expr::Choice(ref binding, tree) => {
                    let nested = if let Some(b) = binding {
                        bindings.push((b.name.text, b.subject, scope));
                        Some(bindings.len() - 1)
                    } else {
                        scope
                    };
                    todo.push((tree, truth, nested));
                }
                Expr::Name => {
                    let mut frame = scope;
                    while let Some(index) = frame {
                        let (name, value, parent) = bindings[index];
                        if name == node.at.text {
                            if expanded.insert((value, truth)) {
                                todo.push((value, truth, parent));
                            }
                            continue 'walk;
                        }
                        frame = parent;
                    }
                    if let Some(prior) = self.saved.get(node.at.text) {
                        for fact in prior.outcomes[usize::from(truth)].as_ref()?.iter() {
                            if seen.insert((fact.condition, fact.truth)) {
                                result.push(*fact);
                            }
                        }
                    }
                }
                Expr::Select(left, yes, no) if matches!(node.at.text, "&&" | "||") => {
                    if let Some(flag) = single_flag(nodes, id) {
                        todo.push((flag, truth, scope));
                        continue;
                    }
                    // True conjunction and false disjunction require both tests.
                    let and = node.at.text == "&&";
                    let right = if and { yes } else { no };
                    if and == truth {
                        todo.push((right, truth, scope));
                        todo.push((left, truth, scope));
                    } else {
                        // Only the other side can produce the requested outcome.
                        for (value, other) in [(left, right), (right, left)] {
                            if let Expr::Constant(v, ty) = nodes[value].kind
                                && ty.width == 1
                                && v != u64::from(truth)
                            {
                                todo.push((other, truth, scope));
                                break;
                            }
                        }
                    }
                }
                Expr::Select(condition, yes, no) => {
                    if matches!(nodes[yes].kind, Expr::Name)
                        && matches!(nodes[no].kind, Expr::Name)
                        && nodes[yes].at.text == nodes[no].at.text
                    {
                        todo.push((yes, truth, scope));
                        continue;
                    }
                    let incompatible = |branch: Id| {
                        matches!(
                            nodes[branch].kind,
                            Expr::Constant(v, ty) if ty.width == 1 && v != u64::from(truth)
                        )
                    };
                    match (incompatible(yes), incompatible(no)) {
                        (true, true) => return None,
                        (false, false) => {}
                        (_, take_yes) => {
                            todo.push((if take_yes { yes } else { no }, truth, scope));
                            todo.push((condition, take_yes, scope));
                        }
                    }
                }
                _ => {
                    if let Some((next, bit)) = compared(nodes, id, truth) {
                        todo.push((next, bit, scope));
                    } else if let Some(fact) = self.scalar_fact(nodes, id, truth)
                        && seen.insert((id, truth))
                    {
                        result.push(fact);
                    }
                }
            }
            if result.len() > MAX_DEPTH {
                return Some(Vec::new());
            }
        }
        Some(result)
    }

    pub(super) fn forget_flag(&mut self, changed: &str) {
        self.saved.remove(changed);
        if !self.saved.is_empty() {
            self.saved
                .retain(|_, test| test.keep(|fact| fact.subject != changed));
        }
    }

    pub(super) fn update_flag(
        &mut self,
        nodes: &[Expression<'s>],
        name: &'s str,
        rhs: Id,
        width: u8,
    ) {
        if width != 1 {
            self.forget_flag(name);
            return;
        }
        let rules = [false, true].map(|truth| self.consequences(nodes, rhs, truth));
        self.saved.remove(name);
        if rules
            .iter()
            .any(|row| row.as_ref().is_none_or(|facts| !facts.is_empty()))
        {
            self.saved.insert(
                name,
                Test {
                    definition: rhs,
                    outcomes: rules.map(|row| row.map(Rc::new)),
                },
            );
        }
    }

    pub(super) fn join_flags(&mut self, incoming: &[Self]) {
        self.saved.clone_from(&incoming[0].saved);
        self.saved.retain(|&name, test| {
            if !self.scalars.contains_key(name)
                || !test.keep(|fact| self.scalars.contains_key(fact.subject))
            {
                return false;
            }
            for arm in &incoming[1..] {
                let Some(other) = arm.saved.get(name) else {
                    return false;
                };
                if test.definition != other.definition {
                    return false;
                }
                for (ours, theirs) in test.outcomes.iter_mut().zip(&other.outcomes) {
                    match (ours, theirs) {
                        (Some(a), Some(b)) if !Rc::ptr_eq(a, b) => {
                            Rc::make_mut(a).retain(|fact| b.contains(fact));
                        }
                        (None, Some(_)) | (Some(_), None) => return false,
                        _ => {}
                    }
                }
            }
            test.has_evidence()
        });
    }
}

impl<'s> Test<'s> {
    fn has_evidence(&self) -> bool {
        self.outcomes
            .iter()
            .any(|row| row.as_ref().is_none_or(|v| !v.is_empty()))
    }

    fn keep(&mut self, allow: impl Fn(&Fact<'s>) -> bool) -> bool {
        for row in self.outcomes.iter_mut().flatten() {
            if !row.iter().all(&allow) {
                Rc::make_mut(row).retain(&allow);
            }
        }
        self.has_evidence()
    }
}
