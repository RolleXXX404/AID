//! Use IEEE instructions without fast-math flags. No helper calls for classification.
use super::*;

pub(super) fn attributes(target: Target, simd: bool) -> &'static str {
    match target {
        Target::Aarch64 if simd => " \"target-features\"=\"+neon,+fp-armv8,-strict-align\"",
        Target::Aarch64 => " \"target-features\"=\"-neon,+fp-armv8,+strict-align\"",
        Target::Riscv64 => " \"target-features\"=\"+m,+a,+f,+d\"",
        // Inherit the selected SSE2/AVX2 profile instead of narrowing it.
        Target::X86_64 if simd => "",
        Target::X86_64 => " \"target-features\"=\"+sse2\"",
        Target::Wasm32 => "",
    }
}

pub(super) fn binary(op: &str) -> &'static str {
    match op {
        "+" => "fadd",
        "-" => "fsub",
        "*" => "fmul",
        "/" => "fdiv",
        "==" => "fcmp oeq",
        "!=" => "fcmp une",
        "<" => "fcmp olt",
        "<=" => "fcmp ole",
        ">" => "fcmp ogt",
        ">=" => "fcmp oge",
        _ => unreachable!("checked FP operation"),
    }
}

pub(super) fn literal(bits: u64, w: u8) -> String {
    format!("bitcast (i{w} {bits} to {})", numeric::llvm_type(w, true))
}

impl<'s> Writer<'_, 's> {
    pub(super) fn floating(&mut self, state: &State<'s>, id: Id, inner: Id) -> String {
        let op = self.module.program.exprs[id].at.text;
        let x = self.value(state, inner);
        let ty = self.module.widths.llvm(inner);
        let width = self.module.widths[inner];
        let target = self.module.widths.llvm(id);
        if numeric::builtin(op).is_some() {
            if ty == target {
                return x;
            }
            let step = if self.module.widths.fp(inner) {
                if width == 32 { "fpext" } else { "fptrunc" }
            } else if self.module.widths.signed(inner) {
                "sitofp"
            } else {
                "uitofp"
            };
            return self.fresh(format!("{step} {ty} {x} to {target}"));
        }
        if matches!(op, "sqrt" | "abs") {
            let name = if op == "sqrt" { "sqrt" } else { "fabs" };
            let function = format!("@llvm.{name}.f{width}");
            self.declarations
                .insert(format!("declare {ty} {function}({ty})"));
            return self.fresh(format!("call {ty} {function}({ty} {x})"));
        }
        let raw = self.fresh(format!("bitcast {ty} {x} to i{width}"));
        let magnitude = self.fresh(format!("and i{width} {raw}, {}", mask(width - 1)));
        let (tiny, infinity) = match width {
            32 => (0x0080_0000u64, 0x7f80_0000u64),
            64 => (0x0010_0000_0000_0000, 0x7ff0_0000_0000_0000),
            _ => unreachable!("checked FP width"),
        };
        let (test, bound) = match op {
            "is_zero" => ("eq", 0),
            "is_inf" => ("eq", infinity),
            "is_nan" => ("ugt", infinity),
            "is_finite" => ("ult", infinity),
            "is_normal" | "is_subnormal" => {
                let (lo, hi) = if op == "is_normal" {
                    (tiny, infinity)
                } else {
                    (1, tiny)
                };
                let delta = self.fresh(format!("sub i{width} {magnitude}, {lo}"));
                return self.fresh(format!("icmp ult i{width} {delta}, {}", hi - lo));
            }
            _ => unreachable!("checked FP predicate"),
        };
        self.fresh(format!("icmp {test} i{width} {magnitude}, {bound}"))
    }
}
