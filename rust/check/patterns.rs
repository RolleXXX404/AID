//! Refine a comma-separated alternative on the binding already evaluated by when.
//! Exclusive stops use u128 so that a final u64::MAX has a representable successor.

use super::{Range, State, signed};
use crate::ast::{Expr, Expression, Id};
use crate::numeric;

pub(super) fn refine<'s>(nodes: &[Expression<'s>], state: &mut State<'s>, test: Id, truth: bool) {
    let mut pending = vec![test];
    let mut subject = None;
    let mut spans = Vec::new();
    while let Some(id) = pending.pop() {
        let node = &nodes[id];
        let key = match &node.kind {
            Expr::Either(a, b) => {
                pending.extend([*a, *b]);
                continue;
            }
            Expr::Interval(span) if !span.negative => span.value,
            Expr::Binary(x, _) if node.at.text == "==" => *x,
            _ => return,
        };
        if !matches!(nodes[key].kind, Expr::Name) || subject.is_some_and(|x| x != key) {
            return;
        }
        subject = Some(key);
        let x = state.scalars[nodes[key].at.text];
        if numeric::floating(x.domain) {
            return;
        }
        let (lo, hi) = match &node.kind {
            Expr::Interval(span) => span.ordered(x.w, x.domain).expect("checked range pattern"),
            Expr::Binary(_, item) => {
                let item = &nodes[*item];
                let bits = match item.kind {
                    Expr::Literal(k) if signed(x.domain) => {
                        numeric::literal(item.at, k, x.w).expect("checked signed pattern")
                    }
                    Expr::Literal(k) | Expr::Constant(k, _) => k,
                    _ => return,
                };
                let k = if signed(x.domain) {
                    bits ^ numeric::sign(x.w)
                } else {
                    bits
                };
                (k, k)
            }
            _ => unreachable!(),
        };
        spans.push((u128::from(lo), u128::from(hi) + 1));
    }

    let name = nodes[subject.expect("nonempty pattern list")].at.text;
    let x = state.scalars[name];
    let mut result: Option<Range> = None;
    let mut include = |first: u128, stop: u128| {
        let lo = first.max(u128::from(x.lo));
        let end = stop.min(u128::from(x.hi) + 1);
        if lo < end {
            let part = Range {
                lo: lo as u64,
                hi: (end - 1) as u64,
                ..x
            };
            result = Some(result.map_or(part, |previous| previous.union(part)));
        }
    };
    if truth {
        for (start, stop) in spans {
            include(start, stop);
        }
    } else {
        spans.sort_unstable();
        let mut cursor = 0;
        for (start, stop) in spans {
            include(cursor, start);
            cursor = cursor.max(stop);
        }
        include(cursor, 1_u128 << x.w);
    }
    if let Some(range) = result {
        state.scalars.insert(name, range);
    } else {
        state.dead = true;
    }
}
