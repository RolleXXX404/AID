"""Feed Rust-generated IR to machine tests only after byte-for-byte comparison."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'target'
RUST = OUT / 'release/aidc-rs'


def checked_ir(source, module, rust, *, fuse_guards=True, simd=None):
    reference = module.ir if simd is None else module.llvm_ir(simd=True)
    if not rust:
        return reference
    if not RUST.is_file():
        raise SystemExit('Run cargo build --offline --locked --release --bin aidc-rs first.')
    options = [] if fuse_guards else ['--no-guard-fusion']
    if simd is not None:
        options.append('--simd=' + simd)
    proc = subprocess.run([RUST, 'raw', '-', '--target', module.target, *options],
                          input=source.encode(), capture_output=True, timeout=30)
    if proc.returncode:
        raise RuntimeError(f'Rust rejected a checked program: {proc.stderr.decode()}')
    if proc.stdout != reference.encode():
        raise ValueError(f'Rust and Python IR differ for {", ".join(module.procs)} on {module.target}')
    return proc.stdout.decode('utf-8')
