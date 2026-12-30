//! Length-prefixed test interface for verification/rust_frontend.py.
//! A single process handles the full corpus without relying on shell quoting.
use aidc::{CodegenOptions, compile_with_proof_groups};
use std::io::{self, BufRead, Read, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let group_size = match args.as_slice() {
        [] => 1,
        [arg, n] if arg == "--group-claims" => n.parse::<usize>()?,
        _ => return Err("expected --group-claims SIZE".into()),
    };
    if !(1..=8).contains(&group_size) {
        return Err("unsupported group size".into());
    }
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut line = String::new();
    while input.read_line(&mut line)? != 0 {
        let (target, size) = line.trim_end().split_once(' ').ok_or("bad case header")?;
        let mut bytes = vec![0; size.parse()?];
        input.read_exact(&mut bytes)?;
        let text = std::str::from_utf8(&bytes)?;
        match compile_with_proof_groups(
            text,
            target.parse()?,
            CodegenOptions::default(),
            &Default::default(),
            group_size,
        ) {
            Ok(module) => {
                let ir = module.llvm_ir();
                writeln!(output, "OK {}", ir.len())?;
                output.write_all(ir.as_bytes())?;
            }
            Err(error) => writeln!(output, "{} {} {}", error.code, error.line, error.column)?,
        }
        line.clear();
    }
    output.flush()?;
    Ok(())
}
