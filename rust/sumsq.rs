//! Structural induction for an explicitly requested sequential sum of squares.
//! Use the typed expression arena, independent of any emitted LLVM syntax.
use crate::ast::{Expr, Id, Mode, Procedure, Program, Stmt};
use crate::numeric::{self, Widths, floating};
use crate::{Diagnostic, Result, real};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumSquares {
    pub input: String,
    pub elements: u32,
    pub element: u8,
    pub accumulator: u8,
}

impl SumSquares {
    pub fn json(&self) -> String {
        // The input is a single checked, unqualified AID identifier.
        format!(
            r#"{{"input":"{}","elements":{},"element":"f{}","accumulator":"f{}","initial":"+0","order":"ascending","operations":["mul.rne","add.rne"]}}"#,
            self.input, self.elements, self.element, self.accumulator
        )
    }
}

fn law(program: &Program<'_>, widths: &Widths, proc: &Procedure<'_>) -> Result<SumSquares> {
    let fail = |reason: &str| {
        proc.name.error(
            "E73",
            format!(
                "{}: ordered sum of squares requires {reason}",
                proc.name.text
            ),
        )
    };
    let [(source, ty)] = proc.params.as_slice() else {
        return Err(fail("one floating input and result"));
    };
    if !proc.fp
        || !floating(proc.returns)
        || !ty.buffer
        || ty.mode != Mode::Loan
        || ty.record.is_some()
        || !floating(ty.domain)
        || ty.width > proc.result
        || !proc.projections.is_empty()
    {
        return Err(fail("a single floating loan buffer with no narrowing"));
    }
    let expressions = &program.exprs;
    let real_at = |id: Id, w: u8| widths.fp(id) && widths[id] == w;
    let named = |id: Id, name: &str| {
        let v = &expressions[id];
        matches!(v.kind, Expr::Name) && v.at.text == name
    };
    let [init, walk, exit] = proc.body.as_slice() else {
        return Err(fail("one counted loop and no early exit"));
    };
    let Stmt::Let {
        mutable: true,
        name: total,
        value: zero,
        ..
    } = &init.kind
    else {
        return Err(fail("one initial accumulator"));
    };
    let node = &expressions[*zero];
    let negative = node.at.text == "-";
    let initial = match node.kind {
        Expr::Decimal(digits) => real::literal(digits, negative, proc.result),
        Expr::Literal(n) => real::integer(n, negative, proc.result),
        Expr::Constant(word, ty) if floating(ty.domain) => Some(word),
        _ => None,
    };
    if !real_at(*zero, proc.result) || initial != Some(0) {
        return Err(fail("positive zero at the result precision"));
    }
    // The parser encloses an inductive loop and any dynamic bound
    // preparation in one scope. A full fixed traversal has only the loop.
    let Stmt::Scope {
        borrow: None,
        index: None,
        body: region,
        discard: false,
    } = &walk.kind
    else {
        return Err(fail("one counted region"));
    };
    let [walk] = region.as_slice() else {
        return Err(fail("a fixed upper bound with no dynamic exit"));
    };
    let Stmt::Walk {
        index,
        count,
        body,
        contract: Some(plan),
    } = &walk.kind
    else {
        return Err(fail("one pre-tested loop"));
    };
    if plan.bound.is_some() || *count != ty.count || plan.clauses.is_empty() {
        return Err(fail("a fixed trip count equal to the full input length"));
    }
    let element = |id: Id| {
        let read = &expressions[id];
        read.at.text == source.text
            && real_at(id, ty.width)
            && matches!(read.kind,Expr::Index(sub) if named(sub,index.text))
    };
    // A widening of a finite binary32 value to binary64 is exact.
    // Conversions after the multiply have different semantics.
    let (update, saved) = match body.as_slice() {
        [single] => (single, None),
        [local, single] => {
            let Stmt::Let { name, value, .. } = &local.kind else {
                return Err(fail("one local binding of the current element"));
            };
            let plain = ty.width == proc.result && element(*value);
            let cast = &expressions[*value];
            let converted = matches!(cast.kind, Expr::Floating(id)
                if numeric::builtin(cast.at.text)==proc.returns && element(id));
            if !real_at(*value, proc.result) || !(plain || converted) {
                return Err(fail("the current element at the result precision"));
            }
            (single, Some(name.text))
        }
        _ => return Err(fail("a single square and a single addition")),
    };
    let Stmt::Assign(dest, sum) = &update.kind else {
        return Err(fail("one accumulator update"));
    };
    let add = &expressions[*sum];
    let Expr::Binary(prior, product) = add.kind else {
        return Err(fail("a separately rounded addition"));
    };
    if dest.text != total.text
        || add.at.text != "+"
        || !named(prior, total.text)
        || !real_at(prior, proc.result)
        || !real_at(*sum, proc.result)
    {
        return Err(fail("the previous accumulator plus exactly one square"));
    }
    let multiply = &expressions[product];
    let factor = |id: Id| {
        real_at(id, proc.result) && saved.map_or_else(|| element(id), |name| named(id, name))
    };
    if multiply.at.text != "*"
        || !real_at(product, proc.result)
        || !matches!(multiply.kind,Expr::Binary(a,b) if factor(a) && factor(b))
    {
        return Err(fail("a separately rounded square of the current element"));
    }
    if !matches!(exit.kind,Stmt::Return(id) if named(id,total.text) && real_at(id,proc.result)) {
        return Err(fail("the final accumulator as the only result"));
    }
    Ok(SumSquares {
        input: source.text.to_owned(),
        elements: *count,
        element: ty.width,
        accumulator: proc.result,
    })
}

pub(super) fn check(
    program: &Program<'_>,
    widths: &Widths,
    required: &[String],
    names: Option<&BTreeMap<String, String>>,
) -> std::result::Result<BTreeMap<String, SumSquares>, Vec<Diagnostic>> {
    let mut laws = BTreeMap::new();
    for requested in required {
        let target = program.procs.iter().find(|p| {
            let label = names
                .and_then(|m| m.get(p.name.text))
                .map_or(p.name.text, String::as_str);
            label == requested
        });
        let Some(proc) = target.filter(|_| !laws.contains_key(requested)) else {
            return Err(vec![
                *program.procs[0]
                    .name
                    .error("E73", format!("expected one function named {requested}")),
            ]);
        };
        let verified = law(program, widths, proc).map_err(|e| vec![*e])?;
        laws.insert(requested.clone(), verified);
    }
    Ok(laws)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CodegenOptions, Target, compile, compile_with_requirements};

    const SOURCE: &str = r#"
        fn squares(x:loan buffer<f64,8>)->f64 uses[fp,read(x)] {
            let mut s:f64=0.0;
            for i in 0..8 invariant [i<=8] {s=s+x[i]*x[i];}
            return s;
        }
    "#;

    fn request(text: &str, name: &str) -> std::result::Result<SumSquares, String> {
        let m = compile_with_requirements(
            text,
            Target::Aarch64,
            false,
            CodegenOptions::default(),
            &Default::default(),
            8,
            &[name.to_owned()],
        )
        .map_err(|e| e[0].code.to_string())?;
        assert_eq!(
            m.llvm_ir(),
            compile(text, Target::Aarch64).unwrap().llvm_ir()
        );
        Ok(m.sumsq(name).unwrap().clone())
    }

    #[test]
    fn require_exact_initial_word_even_for_a_signed_zero() {
        for value in ["0", "0.0", "0e0"] {
            let input = SOURCE.replace("=0.0;", &format!("={value};"));
            assert_eq!(request(&input, "squares").unwrap().elements, 8);
        }
        for value in ["-0", "-0.0", "1.0"] {
            let input = SOURCE.replace("=0.0;", &format!("={value};"));
            assert_eq!(request(&input, "squares").unwrap_err(), "E73");
        }
    }

    #[test]
    fn preserve_linked_fold_and_multiplication_width() {
        let example = include_str!("../examples/arithmetic/sumsq.aid");
        let public = example.replace("proc power", "pub proc power");
        let source = format!("module instrumentation {{\n{public}\n}}");
        let name = "instrumentation::power";
        let law = request(&source, name).unwrap();
        assert_eq!(
            (law.element, law.accumulator, law.elements),
            (32, 64, 16384)
        );
        assert_eq!(request(&source, "power").unwrap_err(), "E73");
        let narrowed = source
            .replace("double(samples[k])", "samples[k]")
            .replace("v * v", "double(v * v)");
        assert_eq!(request(&narrowed, name).unwrap_err(), "E73");
    }

    #[test]
    fn no_repetition_skipped_elements_or_missing_induction() {
        for (old, new, error) in [
            ("x[i]", "x[0]", "E73"),
            ("0..8", "0..7", "E73"),
            ("i<=8", "i<8", "E88"),
            ("return s;", "return 0.0;", "E73"),
            ("s+x[i]*x[i]", "x[i]*x[i]+s", "E73"),
        ] {
            assert_eq!(
                request(&SOURCE.replace(old, new), "squares").unwrap_err(),
                error
            );
        }
    }
}
