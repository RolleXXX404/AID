//! Length-prefixed test interface for verification/rust_frontend.py.
//! A single process handles the full corpus without relying on shell quoting.
use aidc::compile;
use std::io::{self, BufRead, Read, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut line = String::new();
    while input.read_line(&mut line)? != 0 {
        let (target, size) = line.trim_end().split_once(' ').ok_or("bad case header")?;
        let mut bytes = vec![0; size.parse()?];
        input.read_exact(&mut bytes)?;
        let text = std::str::from_utf8(&bytes)?;
        match compile(text, target.parse()?) {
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
