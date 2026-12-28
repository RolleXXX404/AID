//! Emit textual LLVM IR from a checked module. No calls to the LLVM library.
use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::{Module, Target};

#[derive(Clone, Default)]
struct State<'s> {
    scalars: BTreeMap<&'s str, String>,
    staged: BTreeMap<u64, String>,
}

struct Writer<'a, 's> {
    module: &'a Module<'s>,
    declarations: &'a mut BTreeSet<String>,
    resources: BTreeMap<&'s str, (usize, Type)>,
    lines: Vec<String>,
    temp: usize,
    labels: usize,
    current: usize,
}

pub fn render(module: &Module<'_>) -> String {
    let mut declarations = BTreeSet::new();
    let mut bodies = Vec::new();
    for proc in &module.program.procs {
        let writer = Writer {
            module,
            declarations: &mut declarations,
            resources: BTreeMap::new(),
            lines: Vec::new(),
            temp: 0,
            labels: 0,
            current: 0,
        };
        bodies.push(writer.function(proc));
    }
    declarations
        .into_iter()
        .chain(bodies)
        .collect::<Vec<_>>()
        .join("\n\n")
        + "\n"
}

fn opcode(op: &str) -> &'static str {
    match op {
        "+" | "+%" => "add",
        "-" | "-%" => "sub",
        "*" | "*%" => "mul",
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

impl<'s> Writer<'_, 's> {
    fn function(mut self, proc: &Procedure<'s>) -> String {
        let mut params = Vec::new();
        let mut state = State::default();
        let signext = self.module.target == Target::Riscv64;
        let mut attribute = "";
        for (i, (name, ty)) in proc.params.iter().enumerate() {
            if ty.kind == Kind::Int {
                let ext = if signext && ty.width == 32 {
                    " signext"
                } else {
                    ""
                };
                params.push(format!("i{}{ext} %p{i}", ty.width));
                state.scalars.insert(name.text, format!("%p{i}"));
            } else {
                self.resources.insert(name.text, (i, *ty));
                params.push(format!("ptr %p{i}"));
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
        let ext = if signext && proc.result == 32 {
            "signext "
        } else {
            ""
        };
        self.lines.push(format!(
            "define {ext}i{} @{}({}){attribute} {{",
            proc.result,
            proc.name.text,
            params.join(", ")
        ));
        self.lines.push("entry:".into());
        self.block(state, &proc.body);
        self.lines.push("}".into());
        self.lines.join("\n")
    }

    fn fresh(&mut self, expr: String) -> String {
        self.temp += 1;
        let name = format!("%v{}", self.temp);
        self.lines.push(format!("  {name} = {expr}"));
        name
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

    fn value(&mut self, state: &State<'s>, id: Id) -> String {
        let node = &self.module.program.exprs[id];
        let w = self.module.widths[id];
        match &node.kind {
            Expr::Name => state.scalars[node.at.text].clone(),
            Expr::Literal(k) => k.to_string(),
            Expr::Acquire(name) => {
                let (p, _) = self.resources[name.text];
                self.fresh(format!(
                    "load atomic i{w}, ptr %p{p} acquire, align {}",
                    w / 8
                ))
            }
            Expr::Index(index) => {
                let (p, ty) = self.resources[node.at.text];
                let access = if ty.kind == Kind::Receipt {
                    "volatile "
                } else {
                    ""
                };
                let idx = self.value(state, *index);
                let iw = self.module.widths[*index];
                let ptr = self.fresh(format!("getelementptr i{w}, ptr %p{p}, i{iw} {idx}"));
                self.fresh(format!("load {access}i{w}, ptr {ptr}, align {}", w / 8))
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
                let code = opcode(node.at.text);
                let a = self.value(state, *left);
                let b = self.value(state, *right);
                self.fresh(format!("{code} i{} {a}, {b}", self.module.widths[*left]))
            }
        }
    }

    fn publish(&mut self, state: &State<'s>, slot: &str) {
        let (p, ty) = self.resources[slot];
        let w = ty.width;
        for i in 0..ty.count {
            let ptr = self.fresh(format!("getelementptr i{w}, ptr %p{p}, i32 {i}"));
            let v = &state.staged[&u64::from(i)];
            self.lines
                .push(format!("  store i{w} {v}, ptr {ptr}, align {}", w / 8));
        }
        self.lines.push(format!(
            "  store atomic i32 %p{p}next, ptr %p{p}tail release, align 4"
        ));
    }

    fn block(&mut self, mut state: State<'s>, body: &Block<'s>) -> Option<State<'s>> {
        for stmt in body {
            match &stmt.kind {
                Stmt::Let { name, value, .. } => {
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
                    let w = self.module.widths[*left];
                    let op = stmt.at.text.trim_end_matches("_checked");
                    let intrinsic = format!("@llvm.u{op}.with.overflow.i{w}");
                    let pair = format!("{{ i{w}, i1 }}");
                    self.declarations
                        .insert(format!("declare {pair} {intrinsic}(i{w}, i{w})"));
                    let a = self.value(&state, *left);
                    let b = self.value(&state, *right);
                    let call = self.fresh(format!("call {pair} {intrinsic}(i{w} {a}, i{w} {b})"));
                    let flag = self.fresh(format!("extractvalue {pair} {call}, 1"));
                    let (bad, ok) = self.branch(&flag);
                    self.mark(bad);
                    self.block(state.clone(), failure);
                    self.mark(ok);
                    let result = self.fresh(format!("extractvalue {pair} {call}, 0"));
                    state.scalars.insert(name.text, result);
                }
                Stmt::Guard(cond, failure) => {
                    let condition = self.value(&state, *cond);
                    let (yes, no) = self.branch(&condition);
                    self.mark(no);
                    self.block(state.clone(), failure);
                    self.mark(yes);
                }
                Stmt::If(cond, success, failure) => {
                    let condition = self.value(&state, *cond);
                    let (yes, no) = self.branch(&condition);
                    let mut join = None;
                    let mut incoming = Vec::new();
                    for (label, arm) in [(yes, success), (no, failure)] {
                        self.mark(label);
                        if let Some(path) = self.block(state.clone(), arm) {
                            let dest = *join.get_or_insert_with(|| {
                                self.labels += 1;
                                self.labels
                            });
                            incoming.push((self.current, path.staged));
                            self.lines.push(format!("  br label %b{dest}"));
                        }
                    }
                    self.mark(join?);
                    let (left, first) = incoming.remove(0);
                    state.staged = first;
                    if let Some((right, other)) = incoming.pop() {
                        for (index, value) in &mut state.staged {
                            if *value != other[index] {
                                let width = self
                                    .resources
                                    .values()
                                    .find(|(_, ty)| ty.kind == Kind::Slot)
                                    .expect("checked slot")
                                    .1
                                    .width;
                                *value = self.fresh(format!(
                                    "phi i{width} [ {value}, %b{left} ], [ {}, %b{right} ]",
                                    other[index]
                                ));
                            }
                        }
                    }
                }
                Stmt::Stage { index, value, .. } => {
                    let v = self.value(&state, *value);
                    state.staged.insert(*index, v);
                }
                Stmt::Return(id) | Stmt::Finish { result: id, .. } => {
                    let v = self.value(&state, *id);
                    if let Stmt::Finish { slot, .. } = stmt.kind {
                        if stmt.at.text == "publish" {
                            self.publish(&state, slot.text);
                        } else if stmt.at.text == "consume" {
                            let (p, _) = self.resources[slot.text];
                            self.lines.push(format!(
                                "  store atomic i32 %p{p}next, ptr %p{p}head release, align 4"
                            ));
                        }
                    }
                    self.lines
                        .push(format!("  ret i{} {v}", self.module.widths[*id]));
                    return None;
                }
            }
        }
        Some(state)
    }
}
