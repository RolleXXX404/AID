"""Feed Rust-generated IR to machine tests only after byte-for-byte comparison."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'target'
RUST = OUT / 'release/aidc-rs'


def example_source(path):
    """Include the same dependencies as the documented --module commands."""
    relative = path.relative_to(ROOT).as_posix()
    prerequisite = {
        'examples/modules/main.aid': 'examples/modules/math.aid',
        'examples/arithmetic/rounding.aid': 'library/fixed.aid',
        'examples/arithmetic/precision.aid': 'library/precision/f32.aid',
    }.get(relative)
    prefix = (ROOT / prerequisite).read_text(encoding='utf-8') + '\n' if prerequisite else ''
    return prefix + path.read_text(encoding='utf-8')


class InconclusiveRustProof(RuntimeError):
    """Preserve E74 without parsing the human diagnostic or retrying the check."""


def checked_ir(source, module, rust, *, fuse_guards=True, simd=None, loops=None,require_sumsq=()):
    loops = module.loop_policy if loops is None else loops
    reference = module.llvm_ir(simd=simd is not None, loops=loops)
    if not rust:
        return reference
    if not RUST.is_file():
        raise SystemExit('Run cargo build --offline --locked --release --bin aidc-rs first.')
    options = [] if fuse_guards else ['--no-guard-fusion']
    for name in require_sumsq:
        options.extend(['--require-sumsq',name])
    if simd is not None:
        options.append('--simd=' + simd)
    if loops != 'expand':
        options.extend(['--loops=' + loops] if type(loops) is str else loops.arguments())
    proc = subprocess.run(
        [RUST, 'raw', '-', '--target', module.target, '--diagnostic-format=json', *options],
        input=source.encode(),
        capture_output=True,
        timeout=30,
    )
    if proc.returncode:
        try:
            data = json.loads(proc.stderr)
        except ValueError:
            data = None
        if not proc.stdout and isinstance(data, dict) and data.get('code') == 'E74':
            raise InconclusiveRustProof(f'Rust E74: {data.get("message", "inconclusive proof")}')
        raise RuntimeError(f'Rust rejected a checked program: {proc.stderr.decode()}')
    if proc.stdout != reference.encode():
        raise ValueError(f'Rust and Python IR differ for {", ".join(module.procs)} on {module.target}')
    return proc.stdout.decode('utf-8')
