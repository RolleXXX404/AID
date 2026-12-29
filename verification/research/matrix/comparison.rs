//! Independent extensional check over two fully typed laws.
//! Do not read the Python schedule, its textual law or any incoming SMT-LIB.
use super::{Checked, Op, Reader, Term, checked, normalized};
use crate::{Result, lexer::Token, solver};
use std::collections::BTreeMap;
use std::fmt::Write;

pub enum Comparison {
    Equivalent(String),
    Different(BTreeMap<String, u64>),
}

fn same_interface(a: &Checked<'_>, b: &Checked<'_>) -> bool {
    a.status == b.status
        && a.input.axes == b.input.axes
        && a.input.params.len() == b.input.params.len()
        && a.input.params.iter().zip(&b.input.params).all(|(x, y)| {
            x.name == y.name && x.edit == y.edit && x.width == y.width && x.axes == y.axes
        })
}

fn literal(n: u64, w: u32) -> String {
    format!("(_ bv{n} {w})")
}
fn cell(param: usize, index: usize) -> String {
    format!("p{param}_{index}")
}

type Cells = BTreeMap<(usize, usize), String>;

struct Encoder {
    lines: String,
    next: usize,
    bindings: Option<Cells>,
}

impl Encoder {
    fn load(&self, id: usize, index: usize) -> String {
        self.bindings
            .as_ref()
            .map_or_else(|| cell(id, index), |row| row[&(id, index)].clone())
    }

    fn bind(&mut self, width: u32, value: String) -> String {
        let n = self.next;
        self.next += 1;
        writeln!(
            self.lines,
            "(define-fun v{n} () (_ BitVec {width}) {value})"
        )
        .unwrap();
        format!("v{n}")
    }

    fn result(&mut self, law: &Checked<'_>) -> String {
        // Scan guards in program order. Once a status becomes nonzero the
        // earlier refusal wins even if later guards would also refuse.
        let width = law.status;
        let zero = literal(0, width);
        let mut result = zero.clone();
        for guard in &law.input.guards {
            let mut failed = format!("(not (= {result} {zero}))");
            let mut breaches = Vec::new();
            for &(id, min, threshold) in &guard.checks {
                let view = &law.input.params[id];
                let cmp = if min { "bvult" } else { "bvugt" };
                for j in 0..view.count {
                    breaches.push(format!(
                        "({cmp} {} {})",
                        self.load(id, j),
                        literal(threshold, view.width)
                    ));
                }
            }
            let code = literal(guard.code, width);
            failed = format!(
                "(ite {failed} {result} (ite (or {}) {code} {zero}))",
                breaches.join(" ")
            );
            result = self.bind(width, failed);
        }
        result
    }

    fn combine(&mut self, op: Token<'_>, width: u32, x: String, y: String) -> Result<String> {
        let text = match op.text {
            "+" | "sum" => format!("(bvadd {x} {y})"),
            "-" => format!("(bvsub {x} {y})"),
            "*" => format!("(bvmul {x} {y})"),
            "max" => format!("(ite (bvuge {x} {y}) {x} {y})"),
            "min" => format!("(ite (bvule {x} {y}) {x} {y})"),
            _ => return Err(op.error("M10", "unknown operator in typed law")),
        };
        Ok(self.bind(width, text))
    }

    fn expression(
        &mut self,
        source: &Reader<'_>,
        node: &Term<'_>,
        width: u32,
        env: &mut Vec<usize>,
    ) -> Result<String> {
        match &node.op {
            Op::Word(n) => Ok(literal(*n, width)),
            Op::Load(id, slots) => {
                let view = &source.params[*id];
                let mut stride = 1;
                let mut offset = 0;
                for (axis, slot) in view.axes.iter().zip(slots).rev() {
                    offset += env[*slot] * stride;
                    stride *= source.axes[axis];
                }
                if offset >= view.count || view.edit || view.width != width {
                    return Err(node.at.error("M10", "invalid reference in checked law"));
                }
                Ok(self.load(*id, offset))
            }
            Op::Binary => {
                let x = self.expression(source, &node.children[0], width, env)?;
                let y = self.expression(source, &node.children[1], width, env)?;
                self.combine(node.at, width, x, y)
            }
            Op::Fold(n) => {
                // Right association is valid after the independent range
                // pass has ruled out unsigned overflow at every subterm.
                let mut term = None;
                for i in (0..*n).rev() {
                    env.push(i);
                    let x = self.expression(source, &node.children[0], width, env)?;
                    env.pop();
                    term = Some(match term {
                        None => x,
                        Some(y) => self.combine(node.at, width, x, y)?,
                    });
                }
                term.ok_or_else(|| node.at.error("M10", "empty reduction"))
            }
        }
    }

    fn outputs(&mut self, law: &Checked<'_>) -> Result<Cells> {
        let mut values = BTreeMap::new();
        for (id, term) in &law.equations {
            let dest = &law.input.params[*id];
            let mut env = vec![0; dest.axes.len()];
            for i in 0..dest.count {
                let value = self.expression(&law.input, term, dest.width, &mut env)?;
                values.insert((*id, i), value);
                // Increment the coordinates directly, independently of the
                // quotient/remainder enumeration of the canonical form.
                for (slot, axis) in env.iter_mut().zip(&dest.axes).rev() {
                    *slot += 1;
                    if *slot < law.input.axes[axis] {
                        break;
                    }
                    *slot = 0;
                }
            }
        }
        Ok(values)
    }
}

fn inputs(a: &Checked<'_>) -> (Encoder, Vec<String>) {
    let mut enc = Encoder {
        lines: format!(
            "(set-logic QF_BV)\n(set-option :timeout {})\n",
            solver::TIMEOUT_MS
        ),
        next: 0,
        bindings: None,
    };
    let mut names = Vec::new();
    for (i, p) in a.input.params.iter().enumerate() {
        for j in 0..p.count {
            let key = cell(i, j);
            writeln!(enc.lines, "(declare-const {key} (_ BitVec {}))", p.width).unwrap();
            names.push(key);
        }
    }
    (enc, names)
}

fn finish(
    a: &Checked<'_>,
    mut enc: Encoder,
    r: String,
    s: String,
    left: Cells,
    right: Cells,
) -> Result<String> {
    let pos = a.input.words[0];
    let total = a
        .input
        .params
        .iter()
        .filter(|v| v.edit)
        .map(|v| v.count)
        .sum::<usize>();
    if left.len() != total || !left.keys().eq(right.keys()) {
        return Err(pos.error("M10", "inconsistent output coverage"));
    }
    let mut same = String::new();
    for (k, v) in left {
        write!(same, " (= {v} {})", right[&k]).unwrap();
    }
    // Both laws assign every edit cell exactly once on zero status and none
    // on refusal. Even a change between two refusal codes is observable.
    writeln!(
        enc.lines,
        "(define-fun claim0 () Bool (and (= {r} {s}) (=> (= {r} {}) (and{same}))))",
        literal(0, a.status)
    )
    .unwrap();
    Ok(enc.lines)
}

fn encode(a: &Checked<'_>, b: &Checked<'_>) -> Result<(String, Vec<String>)> {
    if !same_interface(a, b) {
        return Err(
            a.input.words[0].error("M14", "the declared axes, views or status width disagree")
        );
    }
    let (mut enc, names) = inputs(a);
    let r = enc.result(a);
    let s = enc.result(b);
    let left = enc.outputs(a)?;
    let right = enc.outputs(b)?;
    Ok((finish(a, enc, r, s, left, right)?, names))
}

pub fn compare(candidate: &str, reference: &str) -> Result<Comparison> {
    let lhs = normalized(candidate)?;
    let rhs = normalized(reference)?;
    let a = checked(&lhs)?;
    let b = checked(&rhs)?;
    let (program, inputs) = encode(&a, &b)?;
    decide(a.input.words[0], program, inputs)
}

fn decide(pos: Token<'_>, program: String, inputs: Vec<String>) -> Result<Comparison> {
    match solver::solve(&program, 1, &inputs) {
        Ok(None) => Ok(Comparison::Equivalent(solver::queries(&program, 1))),
        Ok(Some((0, data))) => Ok(Comparison::Different(data)),
        Ok(Some(_)) => Err(pos.error("M13", "unexpected reference comparison model")),
        Err(e) => Err(pos.error("M13", format!("reference comparison inconclusive: {e}"))),
    }
}

// Independently derive the only permitted public interface. An intermediate
// is identified by its name, exact axis sequence, shape and word width.
fn connection(a: &Checked<'_>, b: &Checked<'_>, whole: &Checked<'_>) -> Result<(usize, usize)> {
    let mismatch = || whole.input.words[0].error("M16", "incompatible matrix chain");
    let [(out, _)] = a.equations.as_slice() else {
        return Err(mismatch());
    };
    let tmp = &a.input.params[*out];
    let input = *b.input.positions.get(tmp.name).ok_or_else(mismatch)?;
    let peer = &b.input.params[input];
    if peer.edit
        || tmp.width != peer.width
        || tmp.axes != peer.axes
        || tmp.count != peer.count
        || a.status != b.status
        || a.status != whole.status
    {
        return Err(mismatch());
    }
    let mut dims = a.input.axes.clone();
    for (&axis, &extent) in &b.input.axes {
        if dims
            .insert(axis, extent)
            .is_some_and(|earlier| earlier != extent)
        {
            return Err(mismatch());
        }
    }
    if dims != whole.input.axes {
        return Err(mismatch());
    }
    let mut expected: Vec<_> = a.input.params.iter().filter(|v| !v.edit).collect();
    for (i, p) in b.input.params.iter().enumerate() {
        if i == input {
            continue;
        }
        if let Some(q) = expected.iter().find(|q| q.name == p.name) {
            if p.edit || p.width != q.width || p.axes != q.axes {
                return Err(mismatch());
            }
        } else {
            expected.push(p);
        }
    }
    if expected.len() != whole.input.params.len()
        || !expected.iter().zip(&whole.input.params).all(|(p, q)| {
            p.name == q.name && p.edit == q.edit && p.width == q.width && p.axes == q.axes
        })
    {
        return Err(mismatch());
    }
    Ok((*out, input))
}

fn external(stage: &Checked<'_>, whole: &Checked<'_>, private: usize) -> Cells {
    let mut bindings = Cells::new();
    for (id, p) in stage.input.params.iter().enumerate() {
        if p.edit || id == private {
            continue;
        }
        let k = whole.input.positions[p.name];
        for i in 0..p.count {
            bindings.insert((id, i), cell(k, i));
        }
    }
    bindings
}

pub fn compare_chain(candidate: &str, producer: &str, consumer: &str) -> Result<Comparison> {
    let fused = normalized(candidate)?;
    let first = normalized(producer)?;
    let second = normalized(consumer)?;
    let whole = checked(&fused)?;
    let a = checked(&first)?;
    let b = checked(&second)?;
    let (out, input) = connection(&a, &b, &whole)?;
    let (mut enc, names) = inputs(&whole);
    let actual = enc.result(&whole);
    let observed = enc.outputs(&whole)?;
    enc.bindings = Some(external(&a, &whole, out));
    let r = enc.result(&a);
    let mut next = external(&b, &whole, input);
    for ((id, index), value) in enc.outputs(&a)? {
        if id != out {
            return Err(a.input.words[0].error("M16", "unexpected intermediate"));
        }
        next.insert((input, index), value);
    }
    enc.bindings = Some(next);
    // Keep every consumer guard, including those omitted by a proposed
    // lowering. A nonzero producer status takes absolute priority.
    let s = enc.result(&b);
    let code = enc.bind(
        whole.status,
        format!("(ite (= {r} {}) {s} {r})", literal(0, whole.status)),
    );
    let mut expected = Cells::new();
    for ((id, index), value) in enc.outputs(&b)? {
        let dest = whole.input.positions[b.input.params[id].name];
        expected.insert((dest, index), value);
    }
    let program = finish(&whole, enc, actual, code, observed, expected)?;
    decide(whole.input.words[0], program, names)
}

#[cfg(test)]
mod tests {
    use super::*;
    const TRANSFORM: &str = include_str!("cases/transform.aid");

    #[test]
    fn nominal_axes_and_status_are_not_erasable() {
        let a = checked(TRANSFORM).unwrap();
        for other in [
            TRANSFORM.replace("Dst", "Target"),
            TRANSFORM.replace("-> u32", "-> u64"),
        ] {
            assert_eq!(
                encode(&a, &checked(&other).unwrap()).unwrap_err().code,
                "M14"
            );
        }
    }

    #[test]
    fn one_closed_query_covers_all_outputs_and_guard_order() {
        let src = include_str!("cases/extrema.aid");
        let a = checked(src).unwrap();
        let (body, names) = encode(&a, &a).unwrap();
        assert_eq!(names.len(), 21);
        assert!(body.contains("bvugt p0_11"));
        assert!(body.contains("bvule"));
        assert!(body.contains("bvuge"));
        assert_eq!(body.matches("(define-fun claim").count(), 1);
        assert!(!body.contains("forall"));
        assert!(!body.contains("(assert "));
    }
}
