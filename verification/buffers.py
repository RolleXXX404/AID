"""Sparse buffer proof growth, address witnesses and target execution."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import describe, interface
from abi_peer import compare
from aidllvm import TARGETS, emit_bundle
from bundle import generate
from check import compile_source, compile_with_proofs
from model import run
from mutation_model import arguments, confirm_violation
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.blocks import checked
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, RUST
from verification.native import native_target

EXAMPLES = ROOT / 'examples'
IMAGE = (EXAMPLES / 'systems/buffers.aid').read_text('ascii')
PAGE = (EXAMPLES / 'arithmetic/spectrum.aid').read_text('ascii')


def page_check(width):
    src = PAGE.replace('f32', f'f{width}')
    broken = src.replace(
        'let first = (bin >> 6) << 6;', 'let first:u32 = when {bin==511 -> 384;else -> (bin >> 6) << 6;};'
    )
    controlled = compile_source(erase(broken))
    safe = compile_source(src)
    data = [dict(re=i, im=-i) for i in range(512)]
    for module, expected in [(safe, 511), (controlled, 447)]:
        out = run(module, 'fetch_bin', [data, 511, dict(re=0, im=0)])
        require(out['objects']['out'] == dict(re=expected, im=-expected), 'wrong page control')
    try:
        compile_source(broken)
    except AidError as ex:
        require(ex.code == 'E72', 'unexpected failure')
        rejected = ex
    else:
        raise ValueError('missed wrong page')
    other = subprocess.run(
        [RUST, 'check', '-', '--diagnostic-format=json'],
        capture_output=True,
        input=broken.encode(),
        timeout=30,
    )
    require(other.returncode == 1 and not other.stdout, 'Rust emitted the wrong selection')
    report = json.loads(other.stderr)
    require(report['code'] == 'E72', 'unexpected Rust failure')
    for frontend, witness in [('Python', rejected.counterexample), ('Rust', report['counterexample'])]:
        error = AidError(rejected.token, 'E72', rejected.message)
        error.counterexample = witness
        fields = witness['inputs']
        require(
            fields['bin'] == '511' and {'spectrum[447].re', 'spectrum[511].re'} <= fields.keys(),
            'wrong addresses',
        )
        args = arguments(controlled.procs['fetch_bin'], fields, {})
        replay = confirm_violation(broken, controlled, 'fetch_bin', error, args)
        print(
            f'PASS {frontend} f{width} wrong page E72 bin=511 actual=447',
            json.dumps(fields, sort_keys=True),
            replay,
            flush=True,
        )


def erase(text):
    return re.sub(r'\bensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)


def sweep(samples):
    for n in (64, 512, 36864, 65536, 1048576, 536870911):
        src = IMAGE.replace('36864', str(n))
        m, proofs = compile_with_proofs(src)
        p = proofs[-1]
        require(p.procedure == 'replace_then_read' and 'alloca' not in m.ir, 'changed example')
        other = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', p.procedure, '--format', 'smt2'], input=src.encode(), timeout=60
        )
        for tag, data in [('Python', p.query.encode()), ('Rust', other)]:
            require(
                b'(set-logic QF_BV)' in data and b'Array' not in data and b'forall' not in data,
                'unexpected logic',
            )
            require(len(data) < 10000, 'dense encoding')
            replay_cost(f'count={n}', tag, data, p, samples)


def execute(folder, text, target, level, ir, module):
    files = emit_bundle(ir, target, level)
    path = folder / 'checked.o'
    path.write_bytes(files['obj'])
    (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
    exercise(
        folder, target, [path], True, native_target(), driver=Path(__file__).with_suffix('.c'), fp=True
    )
    if target == 'wasm32':
        with group_claims(8):
            built, _ = generate(
                module, text.encode(), level, False, wasm_export=('fetch_bin', 'replace_then_read')
            )
        for name in ('module.mjs', 'module.wasm'):
            (folder / name).write_bytes(built[name])
        script = Path(__file__).with_suffix('.mjs').read_text('ascii')
        subprocess.run(['node', '--input-type=module', '-e', script], cwd=folder, check=True, timeout=30)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, help='only compare formula sizes and replay times')
    parser.add_argument('--target', choices=TARGETS)
    args = parser.parse_args()
    if args.samples is not None:
        require(not args.target and 1 <= args.samples <= 100, 'expected 1..100 samples with no target')
        sweep(args.samples)
        return
    with TemporaryDirectory() as work:
        for w in (32, 64):
            page_check(w)
            types, proc = PAGE.replace('f32', f'f{w}').split('proc fetch_bin')
            text = types + IMAGE + 'proc fetch_bin' + proc
            ref = None
            for target in [args.target] if args.target else TARGETS:
                m, ir, proofs = checked(text, target, 'expand')
                plain, other, _ = checked(erase(text), target, 'expand')
                require(
                    ir == other and len(proofs) == 3 and describe(m)['version'] == 6,
                    'changed buffer semantics',
                )
                require(
                    not any(x in ir for x in ('alloca', 'memcpy', 'memmove')),
                    'implicit buffer allocation or copy',
                )
                compare(m, interface(plain))
                if ref is None:
                    ref = interface(m)
                compare(m, ref)
                for opt in range(4):
                    files = execute(Path(work), text, target, opt, ir, m)
                    require(files == emit_bundle(other, target, opt), 'postconditions affect target')
                    print(
                        f'PASS {target} f{w} O{opt} {len(files["obj"])} bytes {sha256(files["obj"]).hexdigest()}',
                        flush=True,
                    )


if __name__ == '__main__':
    main()
