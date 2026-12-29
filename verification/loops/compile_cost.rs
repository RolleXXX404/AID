//! Time the independent checked Rust frontend in one process. No LLVM bindings.
use aidc::{CodegenOptions, Target, compile_with_options};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    let source = std::fs::read_to_string("input.aid").unwrap();
    let rounds: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let simd = std::env::args().nth(2).unwrap() == "neon";
    let modes = ["expand", "auto", "keep", "4"];
    let reference = modes.map(|key| std::fs::read_to_string(format!("{key}.ll")).unwrap());
    for block in 0..rounds + 4 {
        for j in 0..4 {
            let i = (block + j) % 4;
            let name = modes[i];
            let options = CodegenOptions {
                loops: name.parse().unwrap(),
                simd,
                ..Default::default()
            };
            let start = Instant::now();
            let module =
                compile_with_options(black_box(&source), Target::Aarch64, options).unwrap();
            let checked = start.elapsed().as_nanos();
            let result = module.llvm_ir();
            let total = start.elapsed().as_nanos();
            assert_eq!(result, reference[i]);
            if block >= 4 {
                println!("{name} {} {checked} {total}", block - 4);
            }
        }
    }
}
