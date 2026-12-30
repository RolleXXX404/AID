"""Verify the numerical changes against a local checkout of the Echo example branch.

The external checkout supplies AID text only. We do not execute any scripts
or prebuilt artifacts from the input directory.
"""

import argparse
from hashlib import sha256
from math import ceil
from pathlib import Path
import re
from statistics import median
import subprocess
from time import perf_counter_ns

from aidllvm import emit_bundle
from bundle import generate
from check import compile_source, compile_with_proofs
from model import run
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.frontend import RUST, checked_ir

REVISION = 'a752bcddde1a0bed2632e2f15efb63c7c3e69ddb'
HASHES = {
    'examples/echo/wave.aid': 'cd7d077d3c3f9aa3f2b0f579beb6c8dc4acd951f7c5186db6a95014b0270a113',
    'examples/echo/gate.aid': 'b1fc506770d5191c208aa0c6baee3f210d90518c9b0ad0449609cba7e1163443',
    'verification/echo/undo.aid': 'a3ebee1e1eeb2e8c7edca946719a3d2952cb36ac2fde6a8deb631e94f0161a43',
}


def sources(root):
    sources = []
    for path, digest in HASHES.items():
        data = (root / path).read_bytes()
        require(sha256(data).hexdigest() == digest, f'different input: {path}')
        sources.append(data.decode('ascii'))
    return tuple(sources)


def procedure(text, name):
    hit = re.search(rf'(?ms)^(?:proc|fn) {name}\(.*?^}}', text)
    require(hit, 'missing numerical entry')
    return hit[0] + '\n'


def variants(wave):
    plain = wave.replace('twice -% other', 'twice - other')
    alternate = re.sub(
        r'(?s)guard twice >= other.*?let v = twice -% other;',
        'let v = sub_checked(twice, other) else return 0;',
        wave,
    )
    checked = re.sub(
        r'(?s)let d2 = (.*?);.*?let r = 64 - d2;', r'let r = sub_checked(64, \1) else return ZERO;', wave
    )
    require(len({plain, alternate, checked, wave}) == 4, 'missing edit site')
    return plain, alternate, checked


def numerical(wave, undo):
    plain, _, checked = variants(wave)
    base = wave[: wave.index('fn reflect')]
    reflect = base + procedure(plain, 'reflect') + undo
    radial = base + procedure(checked, 'pulse')
    original = compile_source(base + procedure(wave, 'pulse'))
    for src, label in [
        (reflect, 'reflect and undo'),
        (radial, 'pulse'),
        (base + procedure(wave, 'absorb'), 'absorb'),
    ]:
        module, proofs = compile_with_proofs(src)
        checked_ir(src, module, True)
        print(f'PASS {label}: {sum(p.conditions for p in proofs)} clauses, Python and Rust', flush=True)
        if src == radial:
            inputs = (*range(10), 2**32 - 1)
            for x in inputs:
                for y in inputs:
                    expected = (1 << 23) + 16 * max(0, 64 - x * x - y * y) ** 3
                    for candidate in (module, original):
                        require(run(candidate, 'pulse', [x, y])['result'] == expected, 'pulse differs')
            print('PASS 121 pulse pairs on both versions', flush=True)
    for wrong in (
        reflect.replace('twice >= other else', 'twice <= other else'),
        radial.replace('64, dx', '2048, dx'),
    ):
        try:
            compile_source(wrong)
        except AidError as ex:
            require(ex.code == 'E16', str(ex))
        else:
            raise ValueError('unproved arithmetic accepted')


def vector(wave):
    plain, alternate, _ = variants(wave)
    saved = None
    for name, text in [('wrapping', wave), ('ordinary', plain), ('checked', alternate)]:
        with group_claims(8):
            module = compile_source(text, 'wasm32', loops='auto')
            raw = checked_ir(text, module, True, simd='simd128')
            files, report = generate(module, text.encode(), 3, False, simd='simd128')
        require(raw.encode() == files['raw.ll'], 'different SIMD input')
        status = report['simd']['functions']['advance']['status']
        print(
            name,
            status,
            'raw',
            sha256(raw.encode()).hexdigest(),
            'object',
            sha256(files['module.o']).hexdigest(),
            flush=True,
        )
        if name == 'wrapping':
            require(status == 'packed', 'original SIMD not found')
            saved = raw
        if name == 'ordinary':
            require(status == 'packed' and saved == raw, 'exact difference changed the hot loop')
            for level in range(4):
                first = emit_bundle(saved, 'wasm32', level, simd='simd128')
                second = emit_bundle(raw, 'wasm32', level, simd='simd128')
                require(first == second, 'different target artifacts')
            print(
                'PASS O0-O3 identical Wasm IR, assembly and object for ordinary and wrapping subtraction',
                flush=True,
            )


def measure(wave, rounds, *, grouped=False):
    require(1 <= rounds <= 100, 'expected between one and 100 replays')
    prefix = wave[: wave.index('fn reflect')]
    pulse = variants(wave)[2]
    group = 8 if grouped else 1
    inputs = [('pulse', wave), ('pulse', pulse)] if grouped else [('absorb', wave), ('pulse', pulse)]
    for label, src in inputs:
        source = prefix + procedure(src, label)
        with group_claims(group):
            _, (proof,) = compile_with_proofs(source)
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', label, '--format', 'smt2', f'--group-claims={group}'],
            input=source.encode(),
            timeout=40,
        )
        exports = [('Python', proof.query.encode()), ('Rust', rust)]
        if grouped:
            label = 'pulse' if src == wave else 'checked'
            command = b'(check-sat-using (then simplify solve-eqs simplify qfbv))'
            require(all(data.count(command) == 1 for _, data in exports), 'missing grouped product command')
            if src == wave:
                # Offline timing control only. Both real checks have succeeded
                # above. No result here can authorize a different build.
                exports.insert(0, ('previous Python', exports[0][1].replace(command, b'(check-sat)')))
        for frontend, data in exports:
            samples = []
            count = ceil(proof.conditions / group)
            require(data.count(b'(check-sat') == count, 'wrong query count')
            for _ in range(rounds):
                start = perf_counter_ns()
                replies = subprocess.check_output(['z3', '-in', '-smt2'], input=data, timeout=30).split()
                samples.append((perf_counter_ns() - start) / 1e6)
                require(replies == [b'unsat'] * count, 'unknown or rejected numerical claim')
            p95 = sorted(samples)[ceil(rounds * 0.95) - 1]
            print(
                f'{label} {frontend} {len(data)} bytes {count} queries',
                f'median {median(samples):.3f} ms p95 {p95:.3f} ms',
                'samples',
                ','.join(f'{v:.3f}' for v in samples),
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    timing = parser.add_mutually_exclusive_group()
    timing.add_argument('--measure', type=int, help='only measure Z3 replays, in fresh processes')
    timing.add_argument('--grouped-pulse', type=int, help='measure one group for each pulse implementation')
    args = parser.parse_args()
    wave, gate, undo = sources(args.checkout)
    print('Local Echo', REVISION, flush=True)
    if args.measure is not None:
        measure(wave, args.measure)
        return
    if args.grouped_pulse is not None:
        measure(wave, args.grouped_pulse, grouped=True)
        return
    numerical(wave, undo)
    checked_ir(gate, compile_source(gate), True)
    print('PASS gate IR', flush=True)
    vector(wave)


if __name__ == '__main__':
    main()
