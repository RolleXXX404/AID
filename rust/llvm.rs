//! Emit textual LLVM IR from a checked module. No calls to the LLVM library.
mod float;
mod loops;
mod windows;
pub use loops::LoopPolicy;
pub(crate) use loops::unmatched;
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::numeric;
use crate::{Core as Module, Target};

#[derive(Clone, Default)]
struct State<'s> {
    mutable: BTreeMap<&'s str, &'static str>,
    scalars: BTreeMap<&'s str, String>,
    staged: BTreeMap<(&'s str, u64), String>,
}

struct Writer<'a, 's> {
    proc: &'a Procedure<'s>,
    module: &'a Module<'s>,
    declarations: &'a mut BTreeSet<String>,
    protected_calls: Option<&'a mut BTreeSet<&'s str>>,
    resources: BTreeMap<&'s str, (usize, Type)>,
    pointers: BTreeMap<&'s str, String>,
    lines: Vec<String>,
    temp: usize,
    labels: usize,
    current: usize,
    buffer_address: Option<(usize, String, Option<usize>, String)>,
    counters: BTreeMap<&'s str, loops::Counter>,
    windows: Option<&'a BTreeMap<usize, u8>>,
}

pub fn render(module: &Module<'_>, fuse_guards: bool) -> String {
    render_with_layout(module, fuse_guards, &BTreeMap::new())
}

fn render_with_layout(
    module: &Module<'_>,
    fuse_guards: bool,
    layout: &BTreeMap<String, BTreeMap<usize, u8>>,
) -> String {
    let mut declarations = BTreeSet::new();
    let mut bodies = Vec::new();
    let mut protected = BTreeSet::new();
    // Calls can only name earlier declarations. A reverse pass through the
    // independently checked source marks helpers reached from protocol code.
    for proc in module.program.procs.iter().rev() {
        let block = module.options.simd
            && (protected.contains(proc.name.text)
                || proc
                    .params
                    .iter()
                    .any(|(_, ty)| matches!(ty.kind, Kind::Signal | Kind::Slot | Kind::Receipt)));
        let writer = Writer {
            windows: layout.get(proc.name.text),
            proc,
            module,
            declarations: &mut declarations,
            protected_calls: block.then_some(&mut protected),
            resources: BTreeMap::new(),
            pointers: BTreeMap::new(),
            lines: Vec::new(),
            temp: 0,
            labels: 0,
            current: 0,
            buffer_address: None,
            counters: BTreeMap::new(),
        };
        bodies.push(writer.function(proc, fuse_guards));
    }
    let ir = declarations
        .into_iter()
        .chain(bodies.into_iter().rev())
        .collect::<Vec<_>>()
        .join("\n\n")
        + "\n";
    let mut ir = if module.options.loops == LoopPolicy::Expand
        && module.options.loop_at.is_empty()
        && !ir.contains("!llvm.loop !AID")
    {
        ir
    } else {
        loops::metadata(ir, module.options.simd)
    };
    if module.target == Target::Riscv64 && module.program.procs.iter().any(|f| f.fp) {
        // Keep the base LP64 calling convention even for an F/D body.
        let next = ir.lines().filter(|s| s.starts_with('!')).count();
        ir.push_str(&format!("\n!llvm.module.flags = !{{!{next}}}\n!{next} = !{{i32 1, !\"target-abi\", !\"lp64\"}}\n"));
    }
    ir
}

fn opcode(op: &str) -> &'static str {
    match op {
        "+" | "+%" => "add",
        "-" | "-%" => "sub",
        "*" | "*%" => "mul",
        "/" => "udiv",
        "%" => "urem",
        "&" => "and",
        "|" => "or",
        "^" => "xor",
        "<<" => "shl",
        ">>" => "lshr",
        "==" => "icmp eq",
        "!=" => "icmp ne",
        ">" => "icmp ugt",
        ">=" => "icmp uge",
        "<" => "icmp ult",
        "<=" => "icmp ule",
        _ => unreachable!(),
    }
}

// Match the checked tree independently of the Python CFG. No calls, reads,
// partial arithmetic in the exit arms, or different error codes may disappear.
fn capacity<'s>(program: &Program<'s>, proc: &Procedure<'s>) -> Option<(&'s str, u8, u64, usize)> {
    if proc.returns.is_some() {
        return None;
    }
    let expr = &program.exprs;
    let literal = |id: Id| match expr[id].kind {
        Expr::Literal(k) => Some(k),
        _ => None,
    };
    let name = |id: Id| matches!(expr[id].kind, Expr::Name).then_some(expr[id].at.text);
    let binary = |id: Id, op: &str| match expr[id].kind {
        Expr::Binary(x, y) if expr[id].at.text == op => Some((x, y)),
        _ => None,
    };
    let guard = |index: usize| {
        let Stmt::Guard(test, failure) = &proc.body.get(index)?.kind else {
            return None;
        };
        let [
            Statement {
                kind: Stmt::Return(id),
                ..
            },
        ] = failure.as_slice()
        else {
            return None;
        };
        Some((*test, literal(*id)?))
    };
    let (a, first) = guard(0)?;
    let (argument, maximum, last) = match &expr[a].kind {
        Expr::Interval(span) if !span.negative && span.first == 1 => {
            (name(span.value)?, u64::try_from(span.last).ok()?, 1)
        }
        _ => {
            let (n, one) = binary(a, ">=")?;
            let (b, second) = guard(1)?;
            let (other, k) = binary(b, "<=")?;
            let argument = name(n)?;
            if first != second || literal(one)? != 1 || name(other)? != argument {
                return None;
            }
            (argument, literal(k)?, 2)
        }
    };
    let (test, failure) = guard(last)?;
    let (bits, zero) = binary(test, "==")?;
    let (value, pred) = binary(bits, "&")?;
    let (base, step) = binary(pred, "-")?;
    if first != failure
        || !maximum.is_power_of_two()
        || literal(zero)? != 0
        || literal(step)? != 1
        || name(value)? != argument
        || name(base)? != argument
    {
        return None;
    }
    Some((argument, program_width(proc, argument)?, maximum, last))
}

fn program_width(proc: &Procedure<'_>, name: &str) -> Option<u8> {
    proc.params.iter().find_map(|(id, ty)| {
        (id.text == name && ty.kind == Kind::Int && ty.domain.is_none()).then_some(ty.width)
    })
}

impl<'s> Writer<'_, 's> {
    fn function(mut self, proc: &Procedure<'s>, fuse_guards: bool) -> String {
        let mut params = Vec::new();
        let mut state = State::default();
        let signext = self.module.target == Target::Riscv64;
        let data = self.module.options.simd && self.protected_calls.is_none();
        let mut attribute = "";
        for (i, (name, ty)) in proc.params.iter().enumerate() {
            if ty.kind == Kind::Int {
                let fp = numeric::floating(ty.domain);
                let ext = if signext && ty.width == 32 && !fp {
                    " signext"
                } else if ty.width == 1 && self.module.target != Target::Aarch64 {
                    " zeroext"
                } else {
                    ""
                };
                params.push(format!("{}{ext} %p{i}", numeric::llvm_type(ty.width, fp)));
                state.scalars.insert(name.text, format!("%p{i}"));
            } else {
                self.resources.insert(name.text, (i, *ty));
                let projection = proc.projections.get(&i).filter(|_| !proc.internal);
                if projection.is_some_and(|p| p.first != i) {
                    continue;
                }
                let writable = projection.map_or_else(|| ty.writable(), |p| p.mode == Mode::Edit);
                let alias = if data && writable { " noalias" } else { "" };
                params.push(format!("ptr{alias} %p{i}"));
                if matches!(ty.kind, Kind::Slot | Kind::Receipt) {
                    let cursor = if ty.kind == Kind::Slot {
                        "tail"
                    } else {
                        "head"
                    };
                    let ext = if signext { " signext" } else { "" };
                    params.push(format!("ptr %p{i}{cursor}"));
                    params.push(format!("i32{ext} %p{i}next"));
                    if ty.kind == Kind::Slot {
                        attribute = " \"no-builtins\"";
                    }
                }
            }
        }
        let fp_result = numeric::floating(proc.returns);
        let ext = if signext && proc.result == 32 && !fp_result {
            "signext "
        } else if proc.result == 1 && self.module.target != Target::Aarch64 {
            "zeroext "
        } else {
            ""
        };
        let candidate = fuse_guards
            .then(|| capacity(&self.module.program, proc))
            .flatten();
        let alignment =
            if self.module.target == Target::Aarch64 && matches!(candidate, Some((_, 32, ..))) {
                " align 16"
            } else {
                ""
            };
        let (linkage, prefix) = if proc.internal {
            ("internal ", "aid.fn.")
        } else {
            ("", "")
        };
        let scalar = if self.protected_calls.is_some() {
            " noimplicitfloat"
        } else {
            ""
        };
        let prefix = if let Some(windows) = self.windows {
            for id in windows.keys() {
                params.push(format!("i{} %pitch{id}", self.pointer_bits()));
            }
            "aid_window_"
        } else {
            prefix
        };
        let features = if proc.fp {
            float::attributes(self.module.target, data)
        } else {
            ""
        };
        self.lines.push(format!(
            "define {linkage}{ext}{} @{prefix}{}({}){alignment}{scalar}{attribute}{features} {{",
            numeric::llvm_type(proc.result, fp_result),
            proc.name.text,
            params.join(", ")
        ));
        self.lines.push("entry:".into());
        if !proc.internal {
            for (&i, p) in &proc.projections {
                if p.first != i {
                    self.lines.push(format!(
                        "  %p{i} = getelementptr i8, ptr %p{}, i32 {}",
                        p.first, p.offset
                    ));
                }
            }
        }
        if let Some((name, w, k, last)) = candidate {
            let n = &state.scalars[name];
            let prev = self.fresh(format!("sub i{w} {n}, 1"));
            let bits = self.fresh(format!("and i{w} {n}, {prev}"));
            let high_mask = mask(w) ^ (k - 1);
            let high = self.fresh(format!("and i{w} {prev}, {high_mask}"));
            let invalid = self.fresh(format!("or i{w} {bits}, {high}"));
            let test = self.fresh(format!("icmp eq i{w} {invalid}, 0"));
            // Keep the labels of the last guard and every later block.
            self.labels = 2 * last;
            let (yes, no) = self.branch(&test);
            self.mark(no);
            if let Stmt::Guard(_, failure) = &proc.body[last].kind {
                self.block(state.clone(), failure);
            }
            self.mark(yes);
            self.block(state, &proc.body[last + 1..]);
        } else {
            self.block(state, &proc.body);
        }
        self.lines.push("}".into());
        self.lines.join("\n")
    }

    fn fresh(&mut self, expr: String) -> String {
        self.temp += 1;
        let name = format!("%v{}", self.temp);
        self.lines.push(format!("  {name} = {expr}"));
        name
    }

    fn address(&mut self, expr: String, offset: Option<usize>) -> String {
        // The entire GEP and the containing basic block must agree. Loads
        // and stores remain distinct even if a call rewrote the same word.
        if let Some((block, key, field, pointer)) = &self.buffer_address
            && *block == self.current
            && *key == expr
            && *field == offset
        {
            return pointer.clone();
        }
        let mut addr = self.fresh(expr.clone());
        if let Some(bytes) = offset {
            addr = self.fresh(format!("getelementptr i8, ptr {addr}, i32 {bytes}"));
        }
        self.buffer_address = Some((self.current, expr, offset, addr.clone()));
        addr
    }

    fn branch(&mut self, cond: &str) -> (usize, usize) {
        self.labels += 2;
        let (yes, no) = (self.labels - 1, self.labels);
        self.lines
            .push(format!("  br i1 {cond}, label %b{yes}, label %b{no}"));
        (yes, no)
    }

    fn mark(&mut self, id: usize) {
        self.current = id;
        self.lines.push(format!("b{id}:"));
    }

    fn membership(&mut self, mut value: String, domain: usize, negative: bool) -> String {
        let d = &self.module.program.domains[domain];
        let width = d.width;
        let test = if let Some(spec) = d.value {
            if spec.low > 0 {
                value = self.fresh(format!("sub i{width} {value}, {}", spec.low));
            }
            self.fresh(format!(
                "icmp ule i{width} {value}, {}",
                spec.high - spec.low
            ))
        } else {
            let mut codes: Vec<_> = d.variants.values().copied().collect();
            codes.sort_unstable();
            let mut result = None;
            for code in codes {
                let hit = self.fresh(format!("icmp eq i{width} {value}, {code}"));
                result = Some(if let Some(prev) = result {
                    self.fresh(format!("or i1 {prev}, {hit}"))
                } else {
                    hit
                });
            }
            result.expect("nonempty domain")
        };
        if negative {
            self.fresh(format!("xor i1 {test}, true"))
        } else {
            test
        }
    }

    fn pointer(&self, name: &'s str) -> String {
        let root = self.proc.root(name);
        self.pointers
            .get(root)
            .cloned()
            .unwrap_or_else(|| format!("%p{}", self.resources[root].0))
    }

    fn decision(&mut self, state: &State<'s>, id: Id) -> (usize, usize) {
        let nodes = &self.module.program.exprs;
        if !logical_test(nodes, id) {
            let flag = self.value(state, id);
            return self.branch(&flag);
        }
        if let Expr::Not(inner) = nodes[id].kind {
            let (yes, no) = self.decision(state, inner);
            return (no, yes);
        }
        let Expr::Select(first, a, b) = nodes[id].kind else {
            unreachable!("expected a logical selection")
        };
        let and = nodes[id].at.text == "&&";
        let (yes, no) = self.decision(state, first);
        self.mark(if and { yes } else { no });
        let (success, failure) = self.decision(state, if and { a } else { b });
        let join = self.label();
        self.mark(if and { no } else { yes });
        self.jump(join);
        self.mark(if and { failure } else { success });
        self.jump(join);
        if and {
            (success, join)
        } else {
            (join, failure)
        }
    }

    fn value(&mut self, state: &State<'s>, id: Id) -> String {
        let node = &self.module.program.exprs[id];
        let w = self.module.widths[id];
        match &node.kind {
            Expr::Fits(..) => unreachable!("contract predicate in body"),
            Expr::Convert(inner, dest) => {
                let operand = self.value(state, *inner);
                self.cast_value(*inner, *dest, operand)
            }
            Expr::Reference(..) => unreachable!("reference outside call"),
            Expr::Old(_) => unreachable!("old in executable code"),
            Expr::Prefix(_) | Expr::History(..) | Expr::Before(..) => {
                unreachable!("acquire history in executable code")
            }
            Expr::Choice(binding, tree) => {
                let mut local = state.clone();
                if let Some(b) = binding {
                    local
                        .scalars
                        .insert(b.name.text, self.value(state, b.subject));
                }
                self.value(&local, *tree)
            }
            Expr::Select(test, left, right) => {
                if let Some(flag) = single_flag(&self.module.program.exprs, id) {
                    return self.value(state, flag);
                }
                let (yes, no) = self.decision(state, *test);
                self.mark(yes);
                let a = self.value(state, *left);
                let l = self.current;
                self.labels += 1;
                let join = self.labels;
                self.lines.push(format!("  br label %b{join}"));
                self.mark(no);
                let b = self.value(state, *right);
                let r = self.current;
                self.lines.push(format!("  br label %b{join}"));
                self.mark(join);
                if a == b {
                    a
                } else {
                    self.fresh(format!(
                        "phi {} [ {a}, %b{l} ], [ {b}, %b{r} ]",
                        self.module.widths.llvm(id)
                    ))
                }
            }
            Expr::Either(left, right) => {
                let a = self.value(state, *left);
                let b = self.value(state, *right);
                self.fresh(format!("or i1 {a}, {b}"))
            }
            Expr::Call(args) => {
                if let Some(helpers) = &mut self.protected_calls {
                    helpers.insert(node.at.text);
                }
                let rv = self.module.target == Target::Riscv64;
                let result = if rv && w == 32 && !self.module.widths.fp(id) {
                    "signext "
                } else if w == 1 && self.module.target != Target::Aarch64 {
                    "zeroext "
                } else {
                    ""
                };
                let mut values = Vec::new();
                let mut projections = Vec::new();
                for &arg in args {
                    if let Expr::Reference(name, _, row) = self.module.program.exprs[arg].kind {
                        let base = self.pointer(name.text);
                        if let Some(id) = row {
                            let ty = self.resources[self.proc.root(name.text)].1;
                            let bytes = self.module.program.records
                                [ty.record.expect("checked record")]
                            .bytes;
                            let width = self.module.widths[id];
                            let index = self.value(state, id);
                            projections.push((
                                values.len(),
                                format!(
                                    "getelementptr [{bytes} x i8], ptr {base}, i{width} {index}"
                                ),
                            ));
                        }
                        values.push(format!("ptr {base}"));
                        continue;
                    }
                    let ty = self.module.widths[arg];
                    let ext = if rv && ty == 32 && !self.module.widths.fp(arg) {
                        " signext"
                    } else if ty == 1 && self.module.target != Target::Aarch64 {
                        " zeroext"
                    } else {
                        ""
                    };
                    values.push(format!(
                        "{}{ext} {}",
                        self.module.widths.llvm(arg),
                        self.value(state, arg)
                    ));
                }
                // Compute all argument values in source order. Materialize
                // the row pointers only after the final value is available.
                for (position, expr) in projections {
                    values[position] = format!("ptr {}", self.fresh(expr));
                }
                self.fresh(format!(
                    "call {result}{} @aid.fn.{}({})",
                    self.module.widths.llvm(id),
                    node.at.text,
                    values.join(", ")
                ))
            }
            Expr::Outcome(_) => unreachable!("postcondition in executable code"),
            Expr::Not(inner) => {
                let value = self.value(state, *inner);
                self.fresh(format!("xor i1 {value}, true"))
            }
            Expr::Name => state.scalars[node.at.text].clone(),
            Expr::Floating(inner) => self.floating(state, id, *inner),
            Expr::Decimal(digits) => float::literal(
                crate::real::literal(digits, node.at.text == "-", w).expect("checked decimal"),
                w,
            ),
            Expr::Literal(k) if self.module.widths.fp(id) => float::literal(
                crate::real::integer(*k, node.at.text == "-", w).expect("checked integer"),
                w,
            ),
            Expr::Constant(k, ty) if numeric::floating(ty.domain) => float::literal(*k, w),
            Expr::Neg(inner) if self.module.widths.fp(id) => {
                let arg = self.value(state, *inner);
                self.fresh(format!("fneg {} {arg}", self.module.widths.llvm(id)))
            }
            Expr::Neg(inner) => {
                let arg = self.value(state, *inner);
                self.fresh(format!("sub i{w} 0, {arg}"))
            }
            Expr::Literal(k) if node.at.text == "-" => (-i128::from(*k)).to_string(),
            Expr::Literal(k) => self.induction(node.induction, *k, w),
            Expr::Constant(k, ty) if numeric::signed(ty.domain) => {
                numeric::value(*k, w).to_string()
            }
            Expr::Constant(k, _) => k.to_string(),
            Expr::Code(inner) | Expr::Wrap(inner, _) | Expr::Unbox(inner) => {
                self.value(state, *inner)
            }
            Expr::Interval(span) => {
                let x = self.value(state, span.value);
                let bits = self.module.widths[span.value];
                let low = span.first;
                if low == span.last {
                    let op = if span.negative { "ne" } else { "eq" };
                    self.fresh(format!("icmp {op} i{bits} {x}, {low}"))
                } else {
                    let delta = if low == 0 {
                        x
                    } else {
                        self.fresh(format!("sub i{bits} {x}, {low}"))
                    };
                    let op = if span.negative { "ugt" } else { "ule" };
                    self.fresh(format!("icmp {op} i{bits} {delta}, {}", span.last - low))
                }
            }
            Expr::Is(inner, domain, negative) => {
                let value = self.value(state, *inner);
                self.membership(value, *domain, *negative)
            }
            Expr::RowField(index, field) => {
                let (_, ty) = self.resources[self.proc.root(node.at.text)];
                let pointer = self.pointer(node.at.text);
                let rec = &self.module.program.records[ty.record.expect("checked record block")];
                let offset = rec.fields[*field as usize].offset;
                let stride = rec.bytes;
                let iw = self.module.widths[*index];
                let idx = self.value(state, *index);
                let expr = format!("getelementptr [{stride} x i8], ptr {pointer}, i{iw} {idx}");
                let address = if ty.buffer && ty.writable() {
                    self.address(expr, Some(offset))
                } else {
                    self.fresh(format!("{expr}, i32 {offset}"))
                };
                self.fresh(format!(
                    "load {}, ptr {address}, align {}",
                    self.module.widths.llvm(id),
                    w / 8
                ))
            }
            Expr::Member(index) => {
                let (p, ty) = self.resources[self.proc.root(node.at.text)];
                let layout = &self.module.program.records[ty.record.expect("checked record")];
                let offset = layout.fields[*index as usize].offset;
                let access = if ty.kind == Kind::Receipt {
                    "volatile "
                } else {
                    ""
                };
                let ptr = self.fresh(format!("getelementptr i8, ptr %p{p}, i32 {offset}"));
                self.fresh(format!(
                    "load {access}{}, ptr {ptr}, align {}",
                    self.module.widths.llvm(id),
                    w / 8
                ))
            }
            Expr::Acquire(name) => {
                let (p, _) = self.resources[name.text];
                self.fresh(format!(
                    "load atomic i{w}, ptr %p{p} acquire, align {}",
                    w / 8
                ))
            }
            Expr::Index(index) => {
                let (p, ty) = self.resources[self.proc.root(node.at.text)];
                let access = if ty.kind == Kind::Receipt {
                    "volatile "
                } else {
                    ""
                };
                let idx = self.value(state, *index);
                let iw = self.module.widths[*index];
                let (iw, idx) = if let Some(&columns) = self.windows.and_then(|m| m.get(&p)) {
                    self.pitched(p, columns, iw, idx)
                } else {
                    (iw, idx)
                };
                let unit = self.module.widths.llvm(id);
                let pointer = self.pointer(node.at.text);
                let expr = format!("getelementptr {unit}, ptr {pointer}, i{iw} {idx}");
                let ptr = if ty.buffer && ty.writable() {
                    self.address(expr, None)
                } else {
                    self.fresh(expr)
                };
                self.fresh(format!("load {access}{unit}, ptr {ptr}, align {}", w / 8))
            }
            Expr::Bits {
                base,
                offset,
                length,
                ..
            } => {
                let value = self.value(state, *base);
                let shifted = self.fresh(format!("lshr i{w} {value}, {offset}"));
                self.fresh(format!("and i{w} {shifted}, {}", mask(*length as u8)))
            }
            Expr::Pack { values, .. } => {
                // All argument expressions (including reads) precede the pure bit operations.
                let parts: Vec<_> = values
                    .iter()
                    .map(|(f, id)| (f.offset, self.value(state, *id)))
                    .collect();
                let mut packed = None;
                for (offset, value) in parts {
                    let part = if offset == 0 {
                        value
                    } else {
                        self.fresh(format!("shl i{w} {value}, {offset}"))
                    };
                    packed = Some(if let Some(prev) = packed {
                        self.fresh(format!("or i{w} {prev}, {part}"))
                    } else {
                        part
                    });
                }
                packed.unwrap_or_else(|| "0".into())
            }
            Expr::Binary(left, right) => {
                let code = if self.module.widths.fp(*left) {
                    float::binary(node.at.text)
                } else if self.module.widths.signed(*left) {
                    match node.at.text {
                        "<" => "icmp slt",
                        "<=" => "icmp sle",
                        ">" => "icmp sgt",
                        ">=" => "icmp sge",
                        "/" => "sdiv",
                        "%" => "srem",
                        ">>" => "ashr",
                        other => opcode(other),
                    }
                } else {
                    opcode(node.at.text)
                };
                let a = self.value(state, *left);
                let b = self.value(state, *right);
                self.fresh(format!(
                    "{code} {} {a}, {b}",
                    self.module.widths.llvm(*left)
                ))
            }
        }
    }

    fn publish(&mut self, state: &State<'s>, slot: &'s str) {
        let (p, ty) = self.resources[slot];
        let layout = ty.record.map(|idx| &self.module.program.records[idx]);
        for i in 0..ty.count {
            let w = ty.element(&self.module.program.records, u64::from(i)).width;
            let (base, offset) =
                layout.map_or((w, i as usize), |r| (8, r.fields[i as usize].offset));
            let ptr = self.fresh(format!("getelementptr i{base}, ptr %p{p}, i32 {offset}"));
            let v = &state.staged[&(slot, u64::from(i))];
            self.lines
                .push(format!("  store i{w} {v}, ptr {ptr}, align {}", w / 8));
        }
        if let Some(layout) = layout {
            for offset in &layout.padding {
                let ptr = self.fresh(format!("getelementptr i8, ptr %p{p}, i32 {offset}"));
                self.lines
                    .push(format!("  store i32 0, ptr {ptr}, align 4"));
            }
        }
        self.lines.push(format!(
            "  store atomic i32 %p{p}next, ptr %p{p}tail release, align 4"
        ));
    }

    fn phi(&mut self, ty: &str, incoming: &[(usize, &str)]) -> String {
        let first = incoming[0].1;
        if incoming.iter().all(|(_, v)| *v == first) {
            return first.to_string();
        }
        let args = incoming
            .iter()
            .map(|(label, value)| format!("[ {value}, %b{label} ]"))
            .collect::<Vec<_>>()
            .join(", ");
        self.fresh(format!("phi {ty} {args}"))
    }

    fn merge(&mut self, state: &mut State<'s>, incoming: &[(usize, State<'s>)]) {
        for (&key, &width) in &state.mutable {
            let inputs: Vec<_> = incoming
                .iter()
                .map(|(label, arm)| (*label, arm.scalars[key].as_str()))
                .collect();
            state.scalars.insert(key, self.phi(width, &inputs));
        }
        for &index in incoming[0].1.staged.keys() {
            let width = self.resources[index.0]
                .1
                .element(&self.module.program.records, index.1)
                .width;
            let inputs: Vec<_> = incoming
                .iter()
                .map(|(label, arm)| (*label, arm.staged[&index].as_str()))
                .collect();
            state
                .staged
                .insert(index, self.phi(numeric::llvm_type(width, false), &inputs));
        }
    }

    // The Wasm guest must link without compiler-rt. In base 2^32 only
    // the most significant limbs and the two cross-term carries are signed.
    fn wasm_product(&mut self, x: &str, y: &str, signed: bool) -> (String, String) {
        let shift = if signed { "ashr" } else { "lshr" };
        let a = self.fresh(format!("and i64 {x}, 4294967295"));
        let b = self.fresh(format!("{shift} i64 {x}, 32"));
        let c = self.fresh(format!("and i64 {y}, 4294967295"));
        let d = self.fresh(format!("{shift} i64 {y}, 32"));
        let ac = self.fresh(format!("mul i64 {a}, {c}"));
        let bc = self.fresh(format!("mul i64 {b}, {c}"));
        let carry = self.fresh(format!("lshr i64 {ac}, 32"));
        let left = self.fresh(format!("add i64 {bc}, {carry}"));
        let ad = self.fresh(format!("mul i64 {a}, {d}"));
        let mid = self.fresh(format!("and i64 {left}, 4294967295"));
        let right = self.fresh(format!("add i64 {ad}, {mid}"));
        let bd = self.fresh(format!("mul i64 {b}, {d}"));
        let first = self.fresh(format!("{shift} i64 {left}, 32"));
        let hi = self.fresh(format!("add i64 {bd}, {first}"));
        let second = self.fresh(format!("{shift} i64 {right}, 32"));
        let high = self.fresh(format!("add i64 {hi}, {second}"));
        let upper = self.fresh(format!("shl i64 {right}, 32"));
        let lower = self.fresh(format!("and i64 {ac}, 4294967295"));
        let expected = if signed {
            self.fresh(format!("ashr i64 {upper}, 63"))
        } else {
            "0".into()
        };
        let overflow = self.fresh(format!("icmp ne i64 {high}, {expected}"));
        (overflow, format!("or i64 {upper}, {lower}"))
    }

    // Return the instruction to emit on success. A failing division
    // must not execute even when its result would be discarded.
    fn checked_value(
        &mut self,
        state: &State<'s>,
        text: &str,
        left: Id,
        right: Id,
    ) -> (String, String) {
        let w = self.module.widths[left];
        let op = match text {
            "offset_checked" => "add",
            "distance_checked" => "sub",
            name => name.trim_end_matches("_checked"),
        };
        let a = self.value(state, left);
        let b = self.value(state, right);
        let signed = self.module.widths.signed(left);
        let prefix = if signed { "s" } else { "u" };
        if self.module.target == Target::Wasm32 && w == 64 && op == "mul" {
            return self.wasm_product(&a, &b, signed);
        }
        if matches!(op, "div" | "rem") {
            let mut flag = self.fresh(format!("icmp eq i{w} {b}, 0"));
            if signed {
                let min = self.fresh(format!("icmp eq i{w} {a}, -{}", numeric::sign(w)));
                let neg = self.fresh(format!("icmp eq i{w} {b}, -1"));
                let overflow = self.fresh(format!("and i1 {min}, {neg}"));
                flag = self.fresh(format!("or i1 {flag}, {overflow}"));
            }
            return (flag, format!("{prefix}{op} i{w} {a}, {b}"));
        }
        let intrinsic = format!("@llvm.{prefix}{op}.with.overflow.i{w}");
        let pair = format!("{{ i{w}, i1 }}");
        self.declarations
            .insert(format!("declare {pair} {intrinsic}(i{w}, i{w})"));
        let call = self.fresh(format!("call {pair} {intrinsic}(i{w} {a}, i{w} {b})"));
        let flag = self.fresh(format!("extractvalue {pair} {call}, 1"));
        (flag, format!("extractvalue {pair} {call}, 0"))
    }

    fn cast_value(&mut self, source: Id, dest: Type, value: String) -> String {
        let t = &self.module.widths;
        if let Some(inst) =
            crate::casts::instruction(&value, t[source], t.fp(source), t.signed(source), dest)
        {
            self.fresh(inst)
        } else {
            value
        }
    }

    fn cast_test(&mut self, source: Id, dest: Type, value: &str) -> String {
        let t = &self.module.widths;
        let mut tests =
            crate::casts::tests(value, t[source], t.fp(source), t.signed(source), dest).into_iter();
        let Some(test) = tests.next() else {
            return "true".into();
        };
        let a = self.fresh(test);
        if let Some(next) = tests.next() {
            let b = self.fresh(next);
            self.fresh(format!("and i1 {a}, {b}"))
        } else {
            a
        }
    }

    // Keep address formatting off the recursive block traversal stack.
    fn store(
        &mut self,
        state: &State<'s>,
        name: crate::lexer::Token<'s>,
        index: u64,
        value: Id,
        address: StoreIndex<'s>,
    ) {
        let (_, ty) = self.resources[self.proc.root(name.text)];
        let pointer = self.pointer(name.text);
        let w = ty.element(&self.module.program.records, index).width;
        let tyname = self.module.widths.llvm(value);
        let v = self.value(state, value);

        let location = |this: &mut Self, constant: u64| match address {
            StoreIndex::Fixed(binding) => format!("i32 {}", this.induction(binding, constant, 32)),
            StoreIndex::BufferRow(id) => {
                format!("i{} {}", this.module.widths[id], this.value(state, id))
            }
        };

        let cell = if ty.block {
            let rec = &self.module.program.records[ty.record.expect("record block")];
            let count = rec.fields.len();
            let offset = rec.fields[index as usize % count].offset;
            let stride = rec.bytes;
            let row = location(self, index / count as u64);
            let expr = format!("getelementptr [{stride} x i8], ptr {pointer}, {row}");
            if matches!(address, StoreIndex::BufferRow(_)) {
                self.address(expr, Some(offset))
            } else {
                self.fresh(format!("{expr}, i32 {offset}"))
            }
        } else {
            let (unit, offset) = ty.record.map_or((tyname, index as usize), |id| {
                (
                    "i8",
                    self.module.program.records[id].fields[index as usize].offset,
                )
            });
            let offset = location(self, offset as u64);
            let expr = format!("getelementptr {unit}, ptr {pointer}, {offset}");
            if matches!(address, StoreIndex::BufferRow(_)) {
                self.address(expr, None)
            } else {
                self.fresh(expr)
            }
        };
        self.lines
            .push(format!("  store {tyname} {v}, ptr {cell}, align {}", w / 8));
    }

    // The snapshots for an expanded retry are needed only at its own site.
    // Keep them out of every nested slice failure or ordinary guard.
    fn expanded_retry(
        &mut self,
        state: &mut State<'s>,
        attempts: &[Attempt<'s>],
        failure: &Block<'s>,
    ) -> Option<()> {
        self.labels += 1;
        let join = self.labels;
        let mut current = state.clone();
        let mut incoming = Vec::with_capacity(attempts.len());
        for step in attempts {
            let after = self.block(current.clone(), &step.body)?;
            let (again, stop) = self.decision(&after, step.condition);
            self.mark(stop);
            self.lines.push(format!("  br label %b{join}"));
            current.staged.clone_from(&after.staged);
            for key in current.mutable.keys() {
                current.scalars.insert(key, after.scalars[key].clone());
            }
            incoming.push((stop, after));
            self.mark(again);
        }
        self.block(current, failure);
        self.mark(join);
        self.merge(state, &incoming);
        Some(())
    }

    fn block(&mut self, mut state: State<'s>, body: &[Statement<'s>]) -> Option<State<'s>> {
        for stmt in body {
            match &stmt.kind {
                Stmt::Slice(part) => {
                    let (root, ty) = self.proc.slices[part.name.text];
                    let (p, parent) = self.resources[root];
                    let base = self.pointer(root);
                    let index = self.value(&state, part.offset);
                    let w = self.module.widths[part.offset];
                    if let Some(failure) = &part.failure {
                        let last = parent.count - ty.count;
                        let test = self.fresh(format!("icmp ule i{w} {index}, {last}"));
                        let (success, fail) = self.branch(&test);
                        self.mark(fail);
                        self.block(state.clone(), failure);
                        self.mark(success);
                    }
                    let unit = if let Some(record) = ty.record {
                        format!("[{} x i8]", self.module.program.records[record].bytes)
                    } else {
                        numeric::llvm_type(ty.width, numeric::floating(ty.domain)).to_string()
                    };
                    let ptr = self.fresh(format!("getelementptr {unit}, ptr {base}, i{w} {index}"));
                    self.resources.insert(part.name.text, (p, ty));
                    self.pointers.insert(part.name.text, ptr);
                }
                Stmt::Fit {
                    name,
                    dest,
                    source,
                    failure,
                } => {
                    let operand = self.value(&state, *source);
                    let ok = self.cast_test(*source, *dest, &operand);
                    let (yes, no) = self.branch(&ok);
                    self.mark(no);
                    self.block(state.clone(), failure);
                    self.mark(yes);
                    let cast = self.cast_value(*source, *dest, operand);
                    state.scalars.insert(name.text, cast);
                }
                Stmt::Move(..) | Stmt::Drop(..) => {}
                Stmt::Store(name, index, value, address) => {
                    self.store(&state, *name, *index, *value, *address);
                }
                Stmt::Limit(..) => {}
                Stmt::Walk { .. } => self.traversal(&mut state, stmt),
                Stmt::Scope {
                    body,
                    index,
                    discard,
                    ..
                } => {
                    if let Some(site) = index
                        && let Some(plan) = self.loop_plan(self.policy(stmt), *site, body)
                    {
                        self.counted(&mut state, *site, body, plan)?;
                        continue;
                    }
                    if !discard {
                        let end = self.block(state.clone(), body)?;
                        state.staged = end.staged;
                        for key in state.mutable.keys() {
                            state.scalars.insert(key, end.scalars[key].clone());
                        }
                    }
                }
                Stmt::Assign(name, value) => {
                    let v = self.value(&state, *value);
                    state.scalars.insert(name.text, v);
                }
                Stmt::Let {
                    name,
                    value,
                    mutable,
                    ..
                } => {
                    if *mutable {
                        state
                            .mutable
                            .insert(name.text, self.module.widths.llvm(*value));
                    }
                    let v = self.value(&state, *value);
                    state.scalars.insert(name.text, v);
                }
                Stmt::Checked {
                    name,
                    left,
                    right,
                    failure,
                    ..
                } => {
                    let (flag, expression) =
                        self.checked_value(&state, stmt.at.text, *left, *right);
                    let (bad, ok) = self.branch(&flag);
                    self.mark(bad);
                    self.block(state.clone(), failure);
                    self.mark(ok);
                    let result = self.fresh(expression);
                    state.scalars.insert(name.text, result);
                }
                Stmt::Guard(cond, failure) => {
                    let (yes, no) = self.decision(&state, *cond);
                    self.mark(no);
                    self.block(state.clone(), failure);
                    self.mark(yes);
                }
                Stmt::If(cond, success, failure) => {
                    let (yes, no) = self.decision(&state, *cond);
                    let mut join = None;
                    let mut incoming = Vec::new();
                    for (label, arm) in [(yes, success), (no, failure)] {
                        self.mark(label);
                        if let Some(path) = self.block(state.clone(), arm) {
                            let dest = *join.get_or_insert_with(|| {
                                self.labels += 1;
                                self.labels
                            });
                            incoming.push((self.current, path));
                            self.lines.push(format!("  br label %b{dest}"));
                        }
                    }
                    self.mark(join?);
                    self.merge(&mut state, &incoming);
                }
                Stmt::Retry {
                    attempts,
                    failure,
                    staged,
                    ..
                } => {
                    if !staged
                        && let Some(factor) =
                            self.policy(stmt).group(attempts.len(), loops::Form::Retry)
                    {
                        self.retry_loop(&mut state, attempts, failure, factor)?;
                        continue;
                    }
                    self.expanded_retry(&mut state, attempts, failure)?;
                }
                Stmt::Stage { slot, index, value } => {
                    let v = self.value(&state, *value);
                    state.staged.insert((self.proc.root(slot.text), *index), v);
                }
                Stmt::Return(id) | Stmt::Finish { result: id, .. } => {
                    let v = self.value(&state, *id);
                    if let Stmt::Finish { actions, .. } = &stmt.kind {
                        for (op, slot) in actions {
                            if op.text == "publish" {
                                self.publish(&state, self.proc.root(slot.text));
                            } else if op.text == "consume" {
                                let (p, _) = self.resources[self.proc.root(slot.text)];
                                self.lines.push(format!(
                                    "  store atomic i32 %p{p}next, ptr %p{p}head release, align 4"
                                ));
                            }
                        }
                    }
                    self.lines
                        .push(format!("  ret {} {v}", self.module.widths.llvm(*id)));
                    return None;
                }
            }
        }
        Some(state)
    }
}
