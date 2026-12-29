//! Emit cyclic IR from a fully checked, bounded AST. Proofs retain all copies.
use super::{Attempt, Induction, State, Statement, Stmt, Writer};
use crate::{CodegenOptions, ast::Program};
use std::str::FromStr;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum LoopPolicy {
    #[default]
    Expand,
    Auto,
    Keep,
    Unroll2,
    Unroll4,
    Unroll8,
    Unroll16,
}

impl FromStr for LoopPolicy {
    type Err = &'static str;
    fn from_str(name: &str) -> Result<Self, Self::Err> {
        Ok(match name {
            "expand" => Self::Expand,
            "auto" => Self::Auto,
            "keep" => Self::Keep,
            "2" => Self::Unroll2,
            "4" => Self::Unroll4,
            "8" => Self::Unroll8,
            "16" => Self::Unroll16,
            _ => return Err("expected loop policy expand, auto, keep, 2, 4, 8, 16"),
        })
    }
}

impl LoopPolicy {
    pub(super) fn group(self, n: usize, form: Form) -> Option<usize> {
        let k = match self {
            Self::Expand => return None,
            Self::Auto => {
                if n <= if matches!(form, Form::Fixed | Form::Vector) {
                    16
                } else {
                    4
                } {
                    return None;
                }
                let mut factor = match form {
                    Form::Dynamic(true) | Form::Vector => 1,
                    Form::Dynamic(false) => 8,
                    Form::Fixed | Form::Retry => 16,
                };
                while factor > 1 {
                    let tail = match form {
                        Form::Dynamic(_) => 1,
                        _ => n % factor,
                    };
                    if factor + tail <= n / 3 {
                        break;
                    }
                    factor /= 2;
                }
                return Some(factor);
            }
            Self::Keep => 1,
            Self::Unroll2 => 2,
            Self::Unroll4 => 4,
            Self::Unroll8 => 8,
            Self::Unroll16 => 16,
        };
        (n >= 2 * k).then_some(k)
    }
}

pub(super) enum Form {
    Fixed,
    Vector,
    Dynamic(bool),
    Retry,
}

enum End<'a> {
    Fixed(u64),
    Dynamic(&'a str),
}

const EDGE: &str = ", !llvm.loop !AID";

pub(crate) fn unmatched(program: &Program<'_>, options: &CodegenOptions) -> Option<(usize, usize)> {
    if options.loop_at.is_empty() {
        return None;
    }
    let mut missing = options.loop_at.clone();
    let mut stack: Vec<_> = program.procs.iter().map(|p| &p.body).collect();
    while let Some(block) = stack.pop() {
        for stmt in block {
            match &stmt.kind {
                Stmt::Scope { body, index, .. } => {
                    if index.is_some() {
                        missing.remove(&(stmt.at.line, stmt.at.column));
                    }
                    stack.push(body);
                }
                Stmt::If(_, yes, no) => {
                    stack.extend([yes, no]);
                }
                Stmt::Guard(_, failure) | Stmt::Checked { failure, .. } => stack.push(failure),
                Stmt::Retry {
                    attempts, failure, ..
                } => {
                    missing.remove(&(stmt.at.line, stmt.at.column));
                    stack.push(failure);
                    stack.extend(attempts.iter().map(|a| &a.body));
                }
                _ => {}
            }
        }
    }
    missing.into_keys().next()
}

pub(super) fn metadata(ir: String, simd: bool) -> String {
    if !ir.contains(EDGE) {
        return ir;
    }
    let first = if simd { 1 } else { 2 };
    let mut ids = first - 1;
    let mut out = String::with_capacity(ir.len());
    for line in ir.lines() {
        if let Some(prefix) = line.strip_suffix(EDGE) {
            ids += 1;
            out.push_str(&format!("{prefix}, !llvm.loop !{ids}\n"));
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push_str("\n!0 = !{!\"llvm.loop.unroll.disable\"}\n");
    if !simd {
        out.push_str("!1 = !{!\"llvm.loop.vectorize.enable\", i1 false}\n");
    }
    let options = if simd { "!0" } else { "!0, !1" };
    for id in first..=ids {
        out.push_str(&format!("!{id} = distinct !{{!{id}, {options}}}\n"));
    }
    out
}

pub(super) struct Counter {
    header: usize,
    lane: usize,
    value: u64,
    word: bool,
    wide: bool,
}

impl Counter {
    fn name(&self) -> String {
        let prefix = format!("%lb{}.i", self.header);
        if self.lane == 0 {
            prefix
        } else {
            format!("{prefix}.{}", self.lane)
        }
    }
    fn definitions(&self) -> Vec<String> {
        let mut lines = Vec::new();
        let name = self.name();
        if self.lane != 0 && (self.word || self.wide) {
            lines.push(format!(
                "  {name} = add i64 %lb{}.i, {}",
                self.header, self.lane
            ));
        }
        if self.word {
            lines.push(format!("  {name}.word = trunc i64 {name} to i32"));
        }
        lines
    }
}

fn continues(body: &[Statement<'_>]) -> bool {
    match body.last().map(|s| &s.kind) {
        Some(Stmt::Return(_) | Stmt::Finish { .. }) => false,
        Some(Stmt::If(_, yes, no)) => continues(yes) || continues(no),
        Some(Stmt::Scope { body, discard, .. }) => *discard || continues(body),
        _ => true,
    }
}

struct Frame<'s> {
    header: usize,
    latch: usize,
    base: usize,
    from: String,
    values: Vec<(&'s str, u8, String)>,
}

impl<'s> Writer<'_, 's> {
    pub(super) fn induction(&mut self, source: Option<&str>, constant: u64, width: u8) -> String {
        if let Some(index) = source
            && let Some(counter) = self.counters.get_mut(index)
        {
            assert_eq!(
                counter.value, constant,
                "induction does not match the proof copy"
            );
            if width == 32 {
                counter.word = true;
                return format!("{}.word", counter.name());
            }
            counter.wide = true;
            return counter.name();
        }
        constant.to_string()
    }

    pub(super) fn policy(&self, stmt: &Statement<'s>) -> LoopPolicy {
        let options = &self.module.options;
        options
            .loop_at
            .get(&(stmt.at.line, stmt.at.column))
            .copied()
            .unwrap_or(options.loops)
    }

    pub(super) fn factor(
        &self,
        mode: LoopPolicy,
        site: Induction<'s>,
        body: &[Statement<'s>],
    ) -> Option<usize> {
        if mode == LoopPolicy::Expand || site.expandable_only {
            return None;
        }
        let n = body.len() - if site.dynamic { 2 } else { 0 };
        if n < 2 {
            return None;
        }
        if site.dynamic {
            let Stmt::If(_, first, _) = &body[2].kind else {
                return None;
            };
            let vector = self.module.options.simd && self.protected_calls.is_none();
            return mode
                .group(n, Form::Dynamic(vector))
                .filter(|_| continues(first));
        }
        let vector = self.module.options.simd
            && self.module.target != crate::Target::Aarch64
            && self.protected_calls.is_none();
        mode.group(n, if vector { Form::Vector } else { Form::Fixed })
    }

    fn label(&mut self) -> usize {
        self.labels += 1;
        self.labels
    }

    fn jump(&mut self, to: usize) {
        self.lines.push(format!("  br label %b{to}"));
    }

    fn open_loop(
        &mut self,
        state: &mut State<'s>,
        header: usize,
        latch: usize,
        start: &str,
    ) -> Frame<'s> {
        let from = if self.current == 0 {
            "entry".into()
        } else {
            format!("b{}", self.current)
        };
        self.jump(header);
        self.mark(header);
        self.lines.push(format!(
            "  %lb{header}.i = phi i64 [ {start}, %{from} ], [ %lb{header}.next, %b{latch} ]"
        ));
        let base = self.lines.len();
        let mut values = Vec::new();
        for (i, (&name, &width)) in state.mutable.iter().enumerate() {
            let initial = state
                .scalars
                .insert(name, format!("%lb{header}.m{i}"))
                .expect("live binding");
            self.lines.push(String::new());
            values.push((name, width, initial));
        }
        Frame {
            header,
            latch,
            base,
            from,
            values,
        }
    }

    fn close_loop(&mut self, state: &mut State<'s>, frame: Frame<'s>, dynamic: bool) {
        let Frame {
            header,
            latch,
            base,
            from,
            values,
        } = frame;
        for (i, (name, width, initial)) in values.into_iter().enumerate() {
            let phi = format!("%lb{header}.m{i}");
            let back = &state.scalars[name];
            self.lines[base + i] =
                format!("  {phi} = phi i{width} [ {initial}, %{from} ], [ {back}, %b{latch} ]");
            if *back == phi {
                state.scalars.insert(name, initial);
            } else if dynamic {
                state.scalars.insert(name, phi);
            }
        }
    }

    fn backedge(&mut self, header: usize, latch: usize, step: usize, stop: Option<(u64, usize)>) {
        self.mark(latch);
        self.lines.push(format!(
            "  %lb{header}.next = add i64 %lb{header}.i, {step}"
        ));
        if let Some((end, exit)) = stop {
            self.lines.push(format!(
                "  %lb{header}.more = icmp ult i64 %lb{header}.next, {end}"
            ));
            self.lines.push(format!(
                "  br i1 %lb{header}.more, label %b{header}, label %b{exit}{EDGE}"
            ));
        } else {
            self.lines.push(format!("  br label %b{header}{EDGE}"));
        }
    }

    pub(super) fn counted(
        &mut self,
        state: &mut State<'s>,
        site: Induction<'s>,
        body: &[Statement<'s>],
        factor: usize,
    ) -> Option<()> {
        let mut live = state.clone();
        let (limit, iterations) = if site.dynamic {
            let Stmt::Let { name, value, .. } = body[0].kind else {
                unreachable!()
            };
            live = self.block(live, &body[..2])?;
            let mut end = live.scalars[name.text].clone();
            if self.module.widths[value] == 32 {
                end = self.fresh(format!("zext i32 {end} to i64"));
            }
            (Some(end), &body[2..])
        } else {
            (None, body)
        };
        let start = site.start.to_string();
        if let Some(stop) = limit {
            let mut first = start;
            let mut offset = 0;
            if factor > 1 {
                // Clamp before subtraction. An empty range can start above n.
                let middle = if site.start == 0 {
                    self.fresh(format!("and i64 {stop}, -{factor}"))
                } else {
                    let short = self.fresh(format!("icmp ult i64 {stop}, {first}"));
                    let top = self.fresh(format!("select i1 {short}, i64 {first}, i64 {stop}"));
                    let span = self.fresh(format!("sub i64 {top}, {first}"));
                    let tail = self.fresh(format!("and i64 {span}, {}", factor - 1));
                    self.fresh(format!("sub i64 {top}, {tail}"))
                };
                live = self.chunk(
                    live,
                    site,
                    &iterations[..factor],
                    &first,
                    End::Dynamic(&middle),
                )?;
                first = middle;
                offset = factor;
            }
            // Reuse a distinct verified copy for the remaining scalar steps.
            let cleanup = Induction {
                start: site.start + offset as u64,
                ..site
            };
            live = self.chunk(
                live,
                cleanup,
                &iterations[offset..offset + 1],
                &first,
                End::Dynamic(&stop),
            )?;
        } else {
            let main = iterations.len() / factor * factor;
            live = self.chunk(
                live,
                site,
                &iterations[..factor],
                &start,
                End::Fixed(site.start + main as u64),
            )?;
            if main < iterations.len() {
                live = self.block(live, &iterations[main..])?;
            }
        }
        for key in state.mutable.keys() {
            state.scalars.insert(key, live.scalars[key].clone());
        }
        Some(())
    }

    fn chunk(
        &mut self,
        mut live: State<'s>,
        site: Induction<'s>,
        steps: &[Statement<'s>],
        start: &str,
        stop: End<'_>,
    ) -> Option<State<'s>> {
        let header = self.label();
        let first = site.dynamic.then(|| self.label());
        let latch = self.label();
        let exit = self.label();
        let frame = self.open_loop(&mut live, header, latch, start);
        if let (End::Dynamic(bound), Some(id)) = (&stop, first) {
            self.lines.push(format!(
                "  %lb{header}.more = icmp ult i64 %lb{header}.i, {bound}"
            ));
            self.lines.push(format!(
                "  br i1 %lb{header}.more, label %b{id}, label %b{exit}"
            ));
            self.mark(id);
        }
        for (lane, step) in steps.iter().enumerate() {
            let block = if site.dynamic {
                let Stmt::If(_, yes, _) = &step.kind else {
                    unreachable!()
                };
                &yes[..]
            } else {
                std::slice::from_ref(step)
            };
            let counter = Counter {
                header,
                lane,
                value: site.start + lane as u64,
                word: false,
                wide: false,
            };
            self.counters.insert(site.index.text, counter);
            let pos = self.lines.len();
            live = self.block(live, block)?;
            let counter = self.counters.remove(site.index.text).expect("active loop");
            self.lines.splice(pos..pos, counter.definitions());
        }
        self.close_loop(&mut live, frame, site.dynamic);
        self.jump(latch);
        self.backedge(
            header,
            latch,
            steps.len(),
            match stop {
                End::Fixed(end) => Some((end, exit)),
                End::Dynamic(_) => None,
            },
        );
        self.mark(exit);
        Some(live)
    }

    fn attempts(
        &mut self,
        state: &mut State<'s>,
        steps: &[Attempt<'s>],
        last: usize,
        done: usize,
        incoming: &mut Vec<(usize, State<'s>)>,
    ) -> Option<()> {
        for (i, step) in steps.iter().enumerate() {
            let after = self.block(state.clone(), &step.body)?;
            let condition = self.value(&after, step.condition);
            for key in state.mutable.keys() {
                state.scalars.insert(key, after.scalars[key].clone());
            }
            incoming.push((self.current, state.clone()));
            let target = if i + 1 == steps.len() {
                last
            } else {
                self.label()
            };
            self.lines.push(format!(
                "  br i1 {condition}, label %b{target}, label %b{done}"
            ));
            if target != last {
                self.mark(target);
            }
        }
        Some(())
    }

    pub(super) fn retry_loop(
        &mut self,
        state: &mut State<'s>,
        attempts: &[Attempt<'s>],
        failure: &[Statement<'s>],
        factor: usize,
    ) -> Option<()> {
        let main = attempts.len() / factor * factor;
        let (header, latch, fail, exit) = (self.label(), self.label(), self.label(), self.label());
        let mut incoming = Vec::new();
        let entry = state.clone();
        let frame = self.open_loop(state, header, latch, "0");
        self.attempts(state, &attempts[..factor], latch, exit, &mut incoming)?;
        self.close_loop(state, frame, false);
        let tail = if main < attempts.len() {
            self.label()
        } else {
            fail
        };
        self.backedge(header, latch, factor, Some((main as u64, tail)));
        if tail != fail {
            self.mark(tail);
            self.attempts(state, &attempts[main..], fail, exit, &mut incoming)?;
        }
        self.mark(fail);
        self.block(state.clone(), failure);
        self.mark(exit);
        for (i, (&key, &width)) in entry.mutable.iter().enumerate() {
            let phi = format!("%lb{header}.m{i}");
            let initial = &entry.scalars[key];
            let terms: Vec<_> = incoming
                .iter()
                .map(|(label, end)| (*label, end.scalars[key].as_str()))
                .collect();
            let result = if terms.iter().all(|(_, v)| v == initial || v == &phi) {
                initial.clone()
            } else {
                self.phi(width, &terms)
            };
            state.scalars.insert(key, result);
        }
        Some(())
    }
}
