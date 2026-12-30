//! Opt-in layout for flat, checked loans. Every address is formed from
//! the original typed index. No pointer to a window may escape to a callee.
use super::{BTreeMap, Kind, Mode, Target, Writer};
use crate::{Body, Module};

fn dimension(text: &str) -> Result<u8, String> {
    if text.starts_with('0') || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err("window dimensions must be positive decimals".into());
    }
    text.parse().map_err(|_| "invalid window size".into())
}

impl Module<'_> {
    /// Unsafe ABI: each base already points to the top left of an admitted
    /// window. The caller must pass the matching row pitches in words.
    pub fn window_ir(&self, requests: &[String], fuse_guards: bool) -> Result<String, String> {
        let Body::Core(unit) = &self.body else {
            return Err("window lowering requires a flat module".into());
        };
        let procs = &unit.program.procs;
        if requests.is_empty() || procs.iter().any(|f| f.internal || !f.slices.is_empty()) {
            return Err("select a window in a module without helpers or contiguous slices".into());
        }
        let mut layout: BTreeMap<String, BTreeMap<usize, u8>> = BTreeMap::new();
        for token in requests {
            let syntax = "expected --window PROC.ARG=ROWSxCOLUMNS";
            let (path, shape) = token.split_once('=').ok_or(syntax)?;
            let (name, key) = path.split_once('.').ok_or(syntax)?;
            let (r, c) = shape.split_once('x').ok_or(syntax)?;
            let (rows, columns) = (dimension(r)?, dimension(c)?);
            let proc = procs
                .iter()
                .find(|f| f.name.text == name)
                .ok_or("unknown window procedure")?;
            if procs
                .iter()
                .any(|f| f.name.text == format!("aid_window_{name}"))
                || proc.returns.is_some()
                || proc.params.iter().any(|(_, ty)| {
                    ty.domain.is_some()
                        || ty.record.is_some()
                        || ty.mode == Mode::Own
                        || ty.buffer
                        || !matches!(ty.kind, Kind::View | Kind::Int)
                })
            {
                return Err("expected unambiguous word and view ABI".into());
            }
            let (id, (_, ty)) = proc
                .params
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n.text == key)
                .ok_or("unknown window parameter")?;
            if ty.kind != Kind::View
                || ty.mode != Mode::Loan
                || !columns.is_power_of_two()
                || u32::from(rows) * u32::from(columns) != ty.count
            {
                return Err("window requires a matching loan with power-of-two row width".into());
            }
            if layout
                .entry(name.to_owned())
                .or_default()
                .insert(id, columns)
                .is_some()
            {
                return Err("duplicate window".into());
            }
        }
        Ok(super::render_with_layout(unit, fuse_guards, &layout))
    }
}

impl Writer<'_, '_> {
    pub(super) fn pointer_bits(&self) -> u8 {
        if self.module.target == Target::Wasm32 {
            32
        } else {
            64
        }
    }

    pub(super) fn pitched(
        &mut self,
        param: usize,
        cols: u8,
        index_bits: u8,
        value: String,
    ) -> (u8, String) {
        let size = self.pointer_bits();
        let base = format!("%win{}", self.temp + 1);
        let index = if index_bits == size {
            value
        } else {
            let op = if index_bits < size { "zext" } else { "trunc" };
            self.lines.push(format!(
                "  {base}.index = {op} i{index_bits} {value} to i{size}"
            ));
            format!("{base}.index")
        };
        let row = cols.trailing_zeros();
        let mask = cols - 1;
        self.lines
            .push(format!("  {base}.row = lshr i{size} {index}, {row}"));
        self.lines
            .push(format!("  {base}.col = and i{size} {index}, {mask}"));
        self.lines.push(format!(
            "  {base}.offset = mul i{size} {base}.row, %pitch{param}"
        ));
        self.lines.push(format!(
            "  {base}.word = add i{size} {base}.offset, {base}.col"
        ));
        (size, format!("{base}.word"))
    }
}
