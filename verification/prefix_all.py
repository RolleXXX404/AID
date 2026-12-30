"""Proof-only prefixes: position witnesses, atomic histories, scalar and vector code."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, SIMD_FEATURES, emit_bundle
from bundle import generate
from check import compile_source, compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.buffers import erase
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, RUST, checked_ir
from verification.native import native_target

EXAMPLES = ROOT / 'examples/systems'
COPY = (EXAMPLES / 'copy_prefix.aid').read_text('ascii')
HISTORY = (EXAMPLES / 'observed_prefix.aid').read_text('ascii')
COMPUTE = Path(__file__).with_suffix('.aid').read_text('ascii')


def queries(samples, history=False):
    sizes = [1, 4, 16, 64, 256] if history else [1, 4, 16, 32, 256, 576, 36864, 65536]
    for size in sizes:
        if history:
            text = HISTORY.replace('u32 = 4;', f'u32 = {size};')
        else:
            text = COPY.replace('65536', str(size))
        _, (proof,) = compile_with_proofs(text)
        second = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', proof.procedure, '--format', 'smt2'],
            input=text.encode(),
            timeout=60,
        )
        for tag, data in [('Python', proof.query.encode()), ('Rust', second)]:
            require(
                data.count(b'(declare-const ordinal ') == 1
                and b'Array' not in data
                and b'exists' not in data
                and b'forall' not in data,
                'unexpected expansion or theory',
            )
            if not history:
                require(len(data) < 16000, 'copy proof grows with capacity')
            if history and size >= 8:
                require(data.count(b'(check-sat-using qfbv)') == proof.conditions, 'wrong history profile')
            replay_cost(f'{proof.procedure} limit={size}', tag, data, proof, samples)


def negative():
    changed = COPY.replace('dst[i] = src[i];', 'if i == 65535 {dst[i]=src[0];} else {dst[i]=src[i];}')
    try:
        compile_source(changed)
    except AidError as ex:
        require(ex.code == 'E88', str(ex))
        failure = ex.counterexample
    else:
        raise ValueError('missed wrong final row')
    r = subprocess.run(
        [RUST, 'raw', '-', '--diagnostic-format=json'],
        capture_output=True,
        input=changed.encode(),
        timeout=45,
    )
    require(r.returncode == 1 and not r.stdout, 'invalid Rust failure')
    report = json.loads(r.stderr)
    require(report['code'] == 'E88', 'invalid Rust code')
    for frontend, row in [('Python', failure), ('Rust', report['counterexample'])]:
        require(
            row['phase'] == 'invariant_step'
            and row['iteration'] == '65535'
            and row['family'] == dict(binder='j', index=65535)
            and row['inputs']['src[0]'] != row['inputs']['src[65535]'],
            str(row),
        )
        print('PASS', frontend, 'E88', json.dumps(row, sort_keys=True), flush=True)


def machine():
    negative()
    source = COPY + COMPUTE
    lean = re.sub(r'\binvariant\s*\[.*?\](?=\s*\{)', 'invariant [i<=count]', erase(source), flags=re.S)
    require('all j in' not in lean and 'ensures' not in lean, 'invalid control')
    with TemporaryDirectory() as work:
        folder = Path(work)
        path = folder / 'checked.o'
        for target in TARGETS:
            if target != 'wasm32':
                old = erase(HISTORY)
                raw = checked_ir(HISTORY, compile_source(HISTORY, target), True)
                plain = checked_ir(old, compile_source(old, target), True)
                require(raw == plain and raw.count('load atomic') == 4, 'new reads')
                for level in range(4):
                    require(
                        emit_bundle(raw, target, level) == emit_bundle(plain, target, level),
                        'observation contract changed the code',
                    )
                print(f'PASS {target} observations O0-O3 four static acquire sites, equal IR and ELF')
            m = compile_source(source, target, loops='keep')
            ref = compile_source(lean, target, loops='keep')
            (folder / 'numbers.h').write_text(interface(m, 'target-c'), encoding='ascii')
            for profile in [None, *(key for key, (cpu, _) in SIMD_FEATURES.items() if cpu == target)]:
                raw = checked_ir(source, m, True, simd=profile)
                control = checked_ir(lean, ref, True, simd=profile)
                require(raw == control and 'ordinal' not in raw and 'alloca' not in raw, 'IR mismatch')
                for level in range(4):
                    required = ('add_prefix',) if level >= 2 and profile else ()
                    with group_claims(8):
                        files, report = generate(
                            m,
                            source.encode(),
                            level,
                            target != 'wasm32',
                            simd=profile,
                            require_simd=required,
                            require_loop=('copy_prefix', 'add_prefix'),
                            no_builtins=True,
                        )
                    mirror = emit_bundle(control, target, level, simd=profile, no_builtins=True)
                    require(
                        all(
                            files[key] == mirror[kind]
                            for kind, key in [('asm', 'module.s'), ('ir', 'target.ll'), ('obj', 'module.o')]
                        ),
                        'stronger contract changed the code',
                    )
                    require(
                        not any(term in mirror['ir'] for term in (b'memcpy', b'memmove', b'alloca')),
                        'unexpected copy or allocation',
                    )
                    obj = mirror['obj']
                    path.write_bytes(obj)
                    exercise(
                        folder,
                        target,
                        [path],
                        True,
                        native_target(),
                        driver=Path(__file__).with_suffix('.c'),
                        simd=profile,
                    )
                    ops = report['simd']['functions']['add_prefix']['packed_opcodes'] if profile else {}
                    print(
                        f'PASS {target} {profile or "default"} O{level} {len(obj)} bytes',
                        sha256(obj).hexdigest(),
                        json.dumps(ops, sort_keys=True),
                        flush=True,
                    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int)
    parser.add_argument('--history', action='store_true')
    args = parser.parse_args()
    if args.samples is not None:
        require(1 <= args.samples <= 100, 'expected 1..100 samples')
        queries(args.samples, args.history)
    else:
        require(not args.history, 'supply --samples to measure acquisition histories')
        machine()


if __name__ == '__main__':
    main()
