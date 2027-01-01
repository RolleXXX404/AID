//! Compare complete proof scripts, declaration order and both raw IR variants.
use std::io::{self, BufRead, Read};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = io::stdin().lock();
    let mut header = String::new();
    let (mut samples, mut proofs, mut queries, mut smt_bytes, mut ir_bytes) = (0, 0, 0, 0, 0);
    while input.read_line(&mut header)? != 0 {
        let (size, name) = header
            .trim_end()
            .split_once(' ')
            .ok_or("missing frame name")?;
        let mut bytes = vec![0; size.parse()?];
        input.read_exact(&mut bytes)?;
        let text = std::str::from_utf8(&bytes)?;
        for group in [1, 8] {
            macro_rules! compile {
                ($lib:ident) => {
                    $lib::compile_with_proof_groups(
                        text,
                        $lib::Target::Aarch64,
                        $lib::CodegenOptions::default(),
                        &Default::default(),
                        group,
                    )
                    .map_err(|e| format!("{name} {} group {group}: {e}", stringify!($lib)))?
                };
            }
            let left = compile!(before);
            let right = compile!(after);
            let first = left.postconditions_smt2()?;
            if first != right.postconditions_smt2()? {
                return Err(format!("different SMT on {name}, group {group}").into());
            }
            proofs += first.len();
            for (_, script) in &first {
                queries += script.matches("(check-sat").count();
                smt_bytes += script.len();
            }
            for (a, b) in [
                (left.llvm_ir(), right.llvm_ir()),
                (left.llvm_ir_unfused(), right.llvm_ir_unfused()),
            ] {
                if a != b {
                    return Err(format!("different LLVM IR on {name}, group {group}").into());
                }
                ir_bytes += a.len();
            }
        }
        samples += 1;
        header.clear();
    }
    if samples == 0 || proofs == 0 || queries == 0 || ir_bytes == 0 {
        return Err("missing test evidence".into());
    }
    println!(
        "PASS {samples} sources, groups 1 and 8, {proofs} matching scripts, {queries} checks, {smt_bytes} SMT bytes, {ir_bytes} IR bytes with and without guard fusion"
    );
    Ok(())
}
