//! Optional Rust experiment. Consume only active reads of a single signal in
//! source order. The prefix predicate is checked when its successor appears.
use super::{Proof, Symbol, bool_ty, bv, plain};
use crate::ast::{Expr, Id, Kind, Program};
use crate::lexer::{Lexer, Token};
use crate::{Body, Result, Target, compile, parser, solver};
use std::fmt::Write as _;

pub struct Rule {
    pub signal: String,
    pub ceiling: u32,
    pub lo: u32,
    pub drop_last: bool,
    pub guarded: bool,
    pub predicate: String,
}

pub struct Failure {
    pub rule: usize,
    pub cause: &'static str,
    pub index: Option<u64>,
    pub trace: Vec<(String, u64)>,
}

pub struct Trial {
    pub smt: String,
    pub count: usize,
    pub failure: Option<Failure>,
}

fn import_predicate<'s>(program: &mut Program<'s>, source: &'s str) -> Result<Id> {
    // The parser builds an isolated expression arena. Copy only pure operations,
    // resolving v/i later to the selected word and its executed ordinal.
    let parsed = parser::parse(Lexer::new(source))?;
    let at = Token {
        text: "rule",
        line: 1,
        column: 1,
    };
    let [proc] = parsed.procs.as_slice() else {
        return Err(at.error("E70", "expected one predicate"));
    };
    let [expr] = proc.ensures.as_slice() else {
        return Err(at.error("E70", "expected one predicate"));
    };
    let base = program.exprs.len();
    let result = base + expr;
    for mut node in parsed.exprs {
        match &mut node.kind {
            Expr::Name if matches!(node.at.text, "v" | "i") => {}
            Expr::Literal(_) => {}
            Expr::Not(id) | Expr::Bits { base: id, .. } => *id += base,
            Expr::Binary(x, y) => {
                *x += base;
                *y += base;
            }
            _ => {
                return Err(node
                    .at
                    .error("E70", "only pure scalar operations on v and i are allowed"));
            }
        }
        program.exprs.push(node);
    }
    Ok(result)
}

fn predicate(
    proof: &mut Proof<'_, '_>,
    id: Id,
    width: u8,
    value: String,
    index: String,
) -> Result<Symbol> {
    proof.bindings.insert("v", Symbol::new(value, plain(width)));
    proof.bindings.insert("i", Symbol::new(index, plain(width)));
    let item = proof.contract(id, Some(bool_ty()), 0);
    proof.bindings.clear();
    item
}

struct Marker {
    bad: String,
    count: String,
}

fn append(proof: &mut Proof<'_, '_>, number: usize, rule: &Rule, id: Id) -> Result<Marker> {
    let name = rule.signal.as_str();
    let &(_, ty) = proof
        .params
        .get(name)
        .filter(|(_, ty)| ty.kind == Kind::Signal)
        .ok_or_else(|| proof.proc.name.error("E70", "expected a signal parameter"))?;
    let w = ty.width;
    let count = proof.cursors[name].count.clone();
    let cap = format!("(bvule {count} {})", bv(rule.ceiling.into(), w));
    let delta = u64::from(rule.drop_last);
    let threshold = bv(u64::from(rule.lo) + delta, w);
    let distance = bv(1 + delta, w);
    let mut previous = bv(0, w);
    let mut truth = String::from("true");
    let mut valid = String::from("true");
    let mut bad = bv(u32::MAX.into(), w);
    let mut checked = false;
    for n in 0..proof.reads.len() {
        let read = &proof.reads[n];
        if read.signal != name {
            continue;
        }
        let active = format!("(= {} #x00000001)", read.active);
        let value = read.symbol.clone();
        let after = read.after.clone();
        // after is one-based. With drop_last, event j+1 makes event j eligible.
        // No arithmetic on an index is required outside this guarded position.
        let eligible = proof.define(1, format!("(and {active} (bvugt {after} {threshold}))"));
        let index = proof.define(
            w,
            format!("(ite {eligible} (bvsub {after} {distance}) {})", bv(0, w)),
        );
        let v = if rule.drop_last {
            let last = proof.define(w, format!("(ite {active} {value} {previous})"));
            std::mem::replace(&mut previous, last)
        } else {
            value
        };
        let term = predicate(proof, id, w, v, index.clone())?;
        checked = true;
        let test = proof.define(1, format!("(and {eligible} {truth} {valid})"));
        bad = proof.define(
            w,
            format!(
                "(ite (and {test} (not (and {} {}))) {index} {bad})",
                term.defined, term.raw
            ),
        );
        valid = proof.define(1, format!("(and {valid} (=> {test} {}))", term.defined));
        truth = proof.define(1, format!("(and {truth} (=> {eligible} {}))", term.raw));
    }
    if !checked {
        // Type errors are visible even if the range is always empty.
        predicate(proof, id, w, bv(0, w), bv(0, w))?;
    }
    if rule.drop_last && !rule.guarded {
        valid = format!("(and (bvugt {count} {}) {valid})", bv(0, w));
    }
    proof.claim(
        number,
        Symbol {
            raw: format!("(and {cap} {truth})"),
            ty: bool_ty(),
            defined: format!("(=> {cap} {valid})"),
        },
    );
    // Keep an explicit name for the separate equivalence check. The sentinel
    // cannot be a selected ordinal in a range of at most 256 elements.
    let key = format!("prefix_bad{number}");
    writeln!(
        proof.smt,
        "(define-fun {key} () (_ BitVec {w}) (ite {cap} {bad} {}))",
        bv(u32::MAX.into(), w)
    )
    .unwrap();
    Ok(Marker { bad: key, count })
}

pub fn check(source: &str, name: &str, rules: &[Rule]) -> Result<Trial> {
    let origin = Token {
        text: "rule",
        line: 1,
        column: 1,
    };
    if rules.is_empty() || rules.len() > 256 {
        return Err(origin.error("E70", "expected 1..256 explicit prefix rules"));
    }
    let mut forms = Vec::new();
    for rule in rules {
        if rule.lo > rule.ceiling || rule.ceiling > 256 {
            return Err(origin.error("E71", "require 0 <= lo <= ceiling <= 256"));
        }
        if rule.predicate.contains(['[', ']', '{', '}', ';']) {
            return Err(origin.error("E70", "expected a pure scalar expression"));
        }
        forms.push(format!(
            "proc rule(v:u64,i:u64)->u32 uses[] ensures [{}] {{return 0;}}",
            rule.predicate
        ));
    }
    // Ordinary compilation and verification must succeed first. Predicate
    // nodes are then appended to this local copy only, never lowered to LLVM.
    let Body::Core(mut core) = compile(source, Target::Aarch64)?.body else {
        return Err(origin.error("E70", "the experiment requires one ordinary source unit"));
    };
    if core.program.procs.iter().any(|p| p.internal) {
        return Err(origin.error("E70", "function summaries are outside the experiment"));
    }
    let ids = forms
        .iter()
        .map(|form| import_predicate(&mut core.program, form))
        .collect::<Result<Vec<_>>>()?;
    let proc = core
        .program
        .procs
        .iter()
        .find(|p| p.name.text == name)
        .ok_or_else(|| origin.error("E70", "unknown procedure"))?;
    let mut proof = Proof::build(&core.program, proc, &core.widths)?;
    proof.smt.push_str("; aid: external prefix experiment\n");
    let start = proof.count();
    let count = start + rules.len();
    let mut names = vec!["coverage".to_owned()];
    let mut markers = Vec::new();
    for (n, (rule, id)) in rules.iter().zip(ids).enumerate() {
        let mark = append(&mut proof, start + n, rule, id)?;
        names.extend([
            format!("d{}", start + n),
            mark.bad.clone(),
            mark.count.clone(),
        ]);
        markers.push(mark);
    }
    for read in &proof.reads {
        names.extend([read.symbol.clone(), read.active.clone()]);
    }
    names.sort();
    names.dedup();
    let result = solver::solve(&proof.smt, count, &names)
        .map_err(|why| proc.name.error("E74", why.to_string()))?;
    let mut failure = None;
    if let Some((claim, model)) = result {
        if model["coverage"] != 1 || !(start..count).contains(&claim) {
            return Err(proc.name.error("E74", "inconsistent base verification"));
        }
        let n = claim - start;
        let rule = &rules[n];
        let mark = &markers[n];
        let observed = model[&mark.count];
        let bad = model[&mark.bad];
        let trace = proof
            .reads
            .iter()
            .filter(|site| model[&site.active] == 1)
            .map(|site| (site.signal.to_string(), model[&site.symbol]))
            .collect::<Vec<_>>();
        let limit = observed > u64::from(rule.ceiling);
        let underflow = observed == 0 && rule.drop_last && !rule.guarded;
        let defined = model[&format!("d{claim}")];
        if observed != trace.iter().filter(|(s, _)| s == &rule.signal).count() as u64
            || defined > 1
            || (limit && defined != 1)
            || (underflow && defined != 0)
            || (!limit
                && !underflow
                && (bad < u64::from(rule.lo)
                    || bad >= observed.saturating_sub(u64::from(rule.drop_last))))
        {
            return Err(proc.name.error("E74", "inconsistent prefix witness"));
        }
        failure = Some(Failure {
            rule: n + 1,
            cause: if defined == 1 { "false" } else { "undefined" },
            index: (!limit && !underflow).then_some(bad),
            trace,
        });
    }
    Ok(Trial {
        smt: solver::queries(&proof.smt, count),
        count,
        failure,
    })
}
