//! Sparse buffer observations. Every load selects from the finite writes
//! preceding it. Initial values at equal addresses must agree (QF_BV).
use super::*;

const LIMIT: usize = 262_144;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Address {
    base: Option<String>,
    displacement: u64,
}

impl Address {
    fn term(&self) -> String {
        match (&self.base, self.displacement) {
            (None, n) => bv(n, 64),
            (Some(start), 0) => start.clone(),
            (Some(start), delta) => format!("(bvadd {start} {})", bv(delta, 64)),
        }
    }

    fn equals(&self, other: &Self) -> String {
        if self.base == other.base {
            return (self.displacement == other.displacement).to_string();
        }
        format!("(= {} {})", self.term(), other.term())
    }
}

#[derive(Clone)]
enum Effect {
    Write {
        address: Address,
        field: u64,
        guard: String,
        value: String,
    },
    Unknown {
        guard: String,
        span: Option<(String, String)>,
    },
}

#[derive(Clone, Copy)]
pub(super) struct Snapshot<'s> {
    pub(super) root: &'s str,
    pub(super) before: usize,
    pub(super) after: usize,
    pub(super) position: Option<(usize, usize)>,
}

type Reads<'s> = BTreeMap<(&'s str, u64, usize), BTreeMap<Address, String>>;

#[derive(Default)]
pub(super) struct Memory<'s> {
    pub(super) formals: BTreeMap<&'s str, Snapshot<'s>>,
    pub(super) labels: BTreeMap<String, (&'s str, Type, u64)>,
    pub(super) post: bool,
    changes: BTreeMap<&'s str, Vec<Effect>>,
    words: Reads<'s>,
    work: usize,
    serial: usize,
}

impl<'s> Memory<'s> {
    pub(super) fn charge(&mut self, amount: usize) -> bool {
        self.work = self.work.saturating_add(amount);
        self.work <= LIMIT
    }

    pub(super) fn check(&self, at: Token<'s>) -> Result<()> {
        if self.work > LIMIT {
            return Err(at.error("E81", "buffer proof exceeds 262144 memory relations"));
        }
        Ok(())
    }

    pub(super) fn version(&self, name: &'s str) -> usize {
        self.changes.get(name).map_or(0, Vec::len)
    }

    pub(super) fn forget(&mut self, root: &'s str, guard: String, span: Option<(String, u32)>) {
        self.forget_span(
            root,
            guard,
            span.map(|(start, n)| (start, bv(u64::from(n), 64))),
        );
    }

    /// Both constant slices and induction frames supply (start, length)
    /// in 64-bit element units. Store the half-open interval only here.
    pub(super) fn forget_span(
        &mut self,
        root: &'s str,
        guard: String,
        span: Option<(String, String)>,
    ) {
        if self.charge(1) {
            let span = span.map(|(start, length)| {
                let end = if start == bv(0, 64) {
                    length
                } else {
                    format!("(bvadd {start} {length})")
                };
                (start, end)
            });
            self.changes
                .entry(root)
                .or_default()
                .push(Effect::Unknown { guard, span });
        }
    }
}

fn widen(raw: String, width: u8) -> String {
    if width == 32 {
        format!("((_ zero_extend 32) {raw})")
    } else {
        raw
    }
}

impl<'s> Proof<'_, 's> {
    pub(super) fn buffer_label(
        &self,
        key: &str,
        name: &str,
        model: &BTreeMap<String, u64>,
    ) -> Option<String> {
        let marker = format!("addr_{key}");
        let Some(&(base, ty, field)) = self.buffers.labels.get(&marker) else {
            return Some(name.to_string());
        };
        let row = model[&marker];
        if row >= u64::from(ty.count) {
            return None;
        }
        let stride = ty.cells(&self.program.records) / u64::from(ty.count);
        Some(ty.cell_label(&self.program.records, base, (row * stride + field) as usize))
    }

    fn address_label(&mut self, key: &str, base: &'s str, ty: Type, addr: &Address, field: u64) {
        let marker = format!("addr_{key}");
        writeln!(
            self.smt,
            "(define-fun {marker} () (_ BitVec 64) {})",
            addr.term()
        )
        .unwrap();
        self.buffers.labels.insert(marker, (base, ty, field));
    }

    fn address(&self, name: &'s str, index: u64, dynamic: Option<String>) -> (Address, u64) {
        let ty = self.view_type(name);
        let stride = ty.cells(&self.program.records) / u64::from(ty.count);
        let mut displacement = index / stride;
        let mut base = dynamic;
        if let Some(region) = self.regions.get(name) {
            if let Some(n) = region.fixed {
                displacement += n;
            } else {
                base = Some(if let Some(k) = base {
                    format!("(bvadd {} {k})", region.start)
                } else {
                    region.start.clone()
                });
            }
        }
        (Address { base, displacement }, index % stride)
    }

    fn initial(&mut self, root: &'s str, addr: &Address, field: u64, generation: usize) -> String {
        let group = (root, field, generation);
        if let Some(existing) = self
            .buffers
            .words
            .get(&group)
            .and_then(|words| words.get(addr))
        {
            return existing.clone();
        }
        let count = self.buffers.words.get(&group).map_or(0, BTreeMap::len);
        if !self.buffers.charge(count + 1) {
            // Exceeding the bound invalidates the entire proof before solver entry.
            return String::new();
        }
        self.buffers.serial += 1;
        let key = format!(
            "{}buf{}",
            if generation == 0 { "" } else { "c" },
            self.buffers.serial
        );
        let ty = self.params[root].1;
        let variable = self.variable(key.clone(), ty.element(&self.program.records, field), key);
        if generation == 0 {
            self.address_label(&variable, root, ty, addr, field);
        }
        let words = self.buffers.words.entry(group).or_default();
        for (other, word) in words.iter() {
            let same = addr.equals(other);
            if same != "false" {
                writeln!(self.smt, "(assert (=> {same} (= {variable} {word})))").unwrap();
            }
        }
        words.insert(addr.clone(), variable.clone());
        variable
    }

    fn at_version(&mut self, root: &'s str, addr: &Address, field: u64, limit: usize) -> String {
        if !self.buffers.charge(limit + 1) {
            return String::new();
        }
        let width = self.params[root]
            .1
            .element(&self.program.records, field)
            .width;
        let mut current = self.initial(root, addr, field, 0);
        for i in 0..limit {
            let (cond, value) = match self.buffers.changes[root][i].clone() {
                Effect::Unknown { mut guard, span } => {
                    if let Some((start, end)) = span {
                        let index = addr.term();
                        guard =
                            format!("(and {guard} (bvule {start} {index}) (bvult {index} {end}))");
                    }
                    (guard, self.initial(root, addr, field, i + 1))
                }
                Effect::Write {
                    address,
                    field: which,
                    guard,
                    value,
                } if field == which => {
                    let same = addr.equals(&address);
                    if same == "false" {
                        continue;
                    }
                    (format!("(and {guard} {same})"), value)
                }
                _ => continue,
            };
            current = self.define(width, format!("(ite {cond} {value} {current})"));
        }
        current
    }

    pub(super) fn buffer_load(
        &mut self,
        name: &'s str,
        index: u64,
        dynamic: Option<(String, u8)>,
    ) -> String {
        let root = self.backing(name);
        let (addr, field) = self.address(name, index, dynamic.map(|(x, w)| widen(x, w)));
        self.at_version(root, &addr, field, self.buffers.version(root))
    }

    pub(super) fn buffer_store(
        &mut self,
        name: &'s str,
        index: u64,
        value: String,
        guard: String,
        dynamic: Option<(String, u8)>,
    ) {
        let root = self.backing(name);
        let (address, field) = self.address(name, index, dynamic.map(|(x, w)| widen(x, w)));
        if self.buffers.charge(1) {
            self.buffers
                .changes
                .entry(root)
                .or_default()
                .push(Effect::Write {
                    address,
                    field,
                    value,
                    guard,
                });
        }
    }

    pub(super) fn buffer_binding(&self, name: &str) -> bool {
        self.buffers.formals.contains_key(name)
            || self.bindings.is_empty() && self.params.get(name).is_some_and(|p| p.1.buffer)
    }

    pub(super) fn buffer_contract(
        &mut self,
        base: Token<'s>,
        index: Id,
        field: u64,
        old: bool,
        depth: usize,
    ) -> Result<Symbol> {
        let name = base.text;
        let (root, end, diagnostic) = if let Some(view) = self.buffers.formals.get(name) {
            (
                view.root,
                if old || !self.buffers.post {
                    view.before
                } else {
                    view.after
                },
                view.position,
            )
        } else {
            if !self
                .proc
                .effects
                .iter()
                .any(|e| e.name.text == name && e.at.text == "read")
            {
                return Err(base.error("E21", "missing buffer read effect"));
            }
            (name, if old { 0 } else { self.buffers.version(name) }, None)
        };
        let ty = self.params[root].1;
        let item = &self.program.exprs[index];
        let constant = match item.kind {
            Expr::Literal(k) if item.at.text == "-" && k != 0 => {
                return Err(base.error("E24", "negative buffer index"));
            }
            Expr::Literal(k) => Some(k),
            Expr::Constant(k, t) if t.domain.is_none() => Some(k),
            _ => None,
        };
        let (addr, defined) = if let Some(k) = constant {
            if k >= u64::from(ty.count) {
                return Err(base.error("E24", "contract index outside buffer"));
            }
            (
                Address {
                    base: None,
                    displacement: k,
                },
                "true".into(),
            )
        } else {
            let sub = self.contract(index, None, depth)?;
            if sub.ty.domain.is_some() || !matches!(sub.ty.width, 32 | 64) {
                return Err(item.at.error("E71", "buffer index must be u32 or u64"));
            }
            let valid = format!(
                "(and {} (bvult {} {}))",
                sub.defined,
                sub.raw,
                bv(ty.count.into(), sub.ty.width)
            );
            (
                Address {
                    base: Some(widen(sub.raw, sub.ty.width)),
                    displacement: 0,
                },
                valid,
            )
        };
        let cell = ty.element(&self.program.records, field);
        let raw = self.at_version(root, &addr, field, end);
        if let Some((call, i)) = diagnostic
            && !self.buffers.post
        {
            let key = format!("arg{}_{i}_b{}", call + 1, self.arguments.len());
            writeln!(self.smt, "(define-fun {key} () {} {raw})", sort(cell.width)).unwrap();
            if signed(cell.domain) {
                self.signed_names.insert(key.clone(), cell.width);
            }
            if floating(cell.domain) {
                self.float_names.insert(key.clone(), cell.width);
            }
            self.address_label(&key, name, ty, &addr, field);
            self.arguments.insert(key.clone(), (call, key));
        }
        Ok(Symbol {
            raw,
            ty: cell,
            defined,
        })
    }
}
