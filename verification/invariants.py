"""Check induction and compare its replay cost with explicit finite expansion."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_with_proofs
from objectinfo import require
from syntax import AidError
from verification.blocks import checked
from verification.buffers import erase
from verification.c11 import exercise
from verification.composition import replay_cost
from verification.frontend import ROOT, RUST
from verification.native import native_target

FILL = (ROOT / 'examples/systems/invariant.aid').read_text('ascii')
EXTRA = Path(__file__).with_suffix('.aid').read_text('ascii')
HEADER = re.compile(r'\s+invariant\s*\[.*?\](?=\s*\{)', flags=re.S)


def compare(samples, largest):
    for n in (1, 4, 16, 64, 256, 576, 36864, 65536):
        text = FILL.replace('65536', str(n))
        for mode, source in [('induction', text), ('expanded', HEADER.sub('', text))]:
            if mode == 'expanded' and n > largest:
                continue
            _, (proof,) = compile_with_proofs(source)
            require(proof.conditions == (16 if mode == 'induction' else 6), 'wrong obligation count')
            other = subprocess.check_output(
                [RUST, 'prove', '-', '--proc', 'fill_prefix', '--format', 'smt2'],
                input=source.encode(),
                timeout=60,
            )
            for frontend, query in [('Python', proof.query.encode()), ('Rust', other)]:
                require(
                    b'forall' not in query and b'Array' not in query and b'exists' not in query,
                    'unexpected quantifier or array',
                )
                if mode == 'induction':
                    require(len(query) < 14000, 'dense induction proof')
                replay_cost(f'words={n} {mode}', frontend, query, proof, samples)


def compare_failure():
    for src, phase, k, reason in [
        (FILL.replace('done: u32 = 0', 'done: u32 = 1'), 'invariant_base', 0, 'false'),
        (FILL.replace('done += 1;', 'if i!=65535 { done += 1; }'), 'invariant_step', 65535, 'false'),
        (
            FILL.replace('i <= count,', 'i <= count, i==65536=>data[i]==value,'),
            'invariant_step',
            65535,
            'undefined',
        ),
    ]:
        try:
            compile_with_proofs(src)
        except AidError as ex:
            require(ex.code == 'E88', str(ex))
            error = ex
        else:
            raise ValueError('missed invariant failure')
        rejected = subprocess.run(
            [RUST, 'raw', '-', '--diagnostic-format=json', '--group-claims=8'],
            capture_output=True,
            input=src.encode(),
            timeout=30,
        )
        require(rejected.returncode == 1 and not rejected.stdout, 'invalid Rust failure')
        rust = json.loads(rejected.stderr)
        require(
            rust['code'] == 'E88' and (rust['line'], rust['column']) == (error.token.line, error.token.col),
            str(rust),
        )
        for test in (error.counterexample, rust['counterexample']):
            require((test['phase'], test['iteration'], test['cause']) == (phase, str(k), reason), str(test))
        print(
            f'PASS both E88 {phase} clause {error.counterexample["condition"]} i={k} cause={reason}',
            flush=True,
        )


def machine():
    compare_failure()
    text = FILL + EXTRA
    lean = HEADER.sub(' invariant [done <= i]', erase(FILL)) + erase(EXTRA)
    require(lean != text, 'missing contract control')
    with TemporaryDirectory() as work:
        folder = Path(work)
        path = folder / 'checked.o'
        for target in TARGETS:
            module, ir, proofs = checked(text, target, 'keep')
            _, control, _ = checked(lean, target, 'expand')
            require(ir == control and 'alloca' not in ir and 'memcpy' not in ir, 'proof-only code escaped')
            require(
                len(proofs) == 4
                and sum(p.conditions for p in proofs) == 47
                and sum(p.invariant_checks for p in proofs) == 34,
                'missing checks',
            )
            (folder / 'numbers.h').write_text(interface(module, 'target-c'), encoding='ascii')
            for level in range(4):
                files = emit_bundle(ir, target, level)
                require(files == emit_bundle(control, target, level), 'changed machine code')
                path.write_bytes(files['obj'])
                exercise(
                    folder, target, [path], True, native_target(), driver=Path(__file__).with_suffix('.c')
                )
                print(
                    f'PASS {target} O{level} 47 obligations, 34 induction checks, same IR, assembly and object',
                    len(files['obj']),
                    sha256(files['obj']).hexdigest(),
                    flush=True,
                )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int)
    parser.add_argument('--largest-expanded', type=int, choices=(0, 4, 16, 64, 256), default=64)
    args = parser.parse_args()
    if args.samples is not None:
        require(1 <= args.samples <= 100, 'expected 1..100 samples')
        compare(args.samples, args.largest_expanded)
    else:
        machine()


if __name__ == '__main__':
    main()
