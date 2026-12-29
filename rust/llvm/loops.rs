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

pub(super) fn metadata(ir: String) -> String {
    if !ir.contains(EDGE) {
        return ir;
    }
    let mut ids = 0;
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
    for id in 1..=ids {
        out.push_str(&format!("!{id} = distinct !{{!{id}, !0}}\n"));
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

    pub(super) fn retain_variable(mode: LoopPolicy, n: usize) -> bool {
        match mode {
            LoopPolicy::Expand => false,
            LoopPolicy::Auto => n > 4,
            _ => n > 1,
        }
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
            return (Self::retain_variable(mode, n) && continues(first)).then_some(1);
        }
        let factor = match mode {
            LoopPolicy::Expand => return None,
            LoopPolicy::Auto => {
                return (n > if self.module.options.simd { 16 } else { 8 }).then_some(1);
            }
            LoopPolicy::Keep => 1,
            LoopPolicy::Unroll2 => 2,
            LoopPolicy::Unroll4 => 4,
            LoopPolicy::Unroll8 => 8,
            LoopPolicy::Unroll16 => 16,
        };
        (n >= 2 * factor).then_some(factor)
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
        start: u64,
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
        let main = iterations.len() / factor * factor;
        let header = self.label();
        let first = site.dynamic.then(|| self.label());
        let latch = self.label();
        let exit = self.label();
        let frame = self.open_loop(&mut live, header, latch, site.start);
        if let (Some(bound), Some(id)) = (limit, first) {
            self.lines.push(format!(
                "  %lb{header}.more = icmp ult i64 %lb{header}.i, {bound}"
            ));
            self.lines.push(format!(
                "  br i1 %lb{header}.more, label %b{id}, label %b{exit}"
            ));
            self.mark(id);
        }
        for (lane, step) in iterations.iter().take(factor).enumerate() {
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
        let bound = (!site.dynamic).then_some((site.start + main as u64, exit));
        self.backedge(header, latch, factor, bound);
        self.mark(exit);
        if main < iterations.len() {
            live = self.block(live, &iterations[main..])?;
        }
        for key in state.mutable.keys() {
            state.scalars.insert(key, live.scalars[key].clone());
        }
        Some(())
    }

    pub(super) fn retry_loop(
        &mut self,
        state: &mut State<'s>,
        attempts: &[Attempt<'s>],
        failure: &[Statement<'s>],
    ) -> Option<()> {
        let (header, latch, fail, exit) = (self.label(), self.label(), self.label(), self.label());
        let frame = self.open_loop(state, header, latch, 0);
        let after = self.block(state.clone(), &attempts[0].body)?;
        let condition = self.value(&after, attempts[0].condition);
        self.lines.push(format!(
            "  br i1 {condition}, label %b{latch}, label %b{exit}"
        ));
        for key in state.mutable.keys() {
            state.scalars.insert(key, after.scalars[key].clone());
        }
        self.close_loop(state, frame, false);
        self.backedge(header, latch, 1, Some((attempts.len() as u64, fail)));
        self.mark(fail);
        self.block(state.clone(), failure);
        self.mark(exit);
        Some(())
    }
}
