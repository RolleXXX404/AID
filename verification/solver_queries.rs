//! Export all checked SMT-LIB files from one invocation of the Rust library.
//! Frames have an ASCII name and byte length followed by exactly those bytes.
use aidc::{CodegenOptions, Target, compile_with_proof_groups};
use std::io::{self, Read, Write};

fn main() {
    let mut source = String::new();
    io::stdin().read_to_string(&mut source).unwrap();
    let module = compile_with_proof_groups(
        &source,
        Target::Aarch64,
        CodegenOptions::default(),
        &Default::default(),
        8,
    )
    .unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (name, query) in module.postconditions_smt2().unwrap() {
        writeln!(out, "{name} {}", query.len()).unwrap();
        out.write_all(query.as_bytes()).unwrap();
    }
    out.flush().unwrap();
}
