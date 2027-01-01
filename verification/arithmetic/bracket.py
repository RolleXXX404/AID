"""Measure checked width comparisons on the pinned local Horizon procedure."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import re
from statistics import median
import subprocess
from time import perf_counter_ns

from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from model import run
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.arithmetic.horizon import source, standalone, timed
from verification.frontend import RUST, checked_ir


def strip(text):
    raw, n = re.subn(r'\s+ensures\s*\[[^]]+\]', '', text)
    require(n == 3 and 'ensures' not in raw, 'unexpected Horizon contract delimiters')
    return raw


def controls(text, group):
    for kind, field in ((1, 'low'), (2, 'high')):
        assign = f'w.{field} = at;'
        require(text.count(assign) == 1, 'wrong update site')
        changed = text.replace(assign, f'w.{field} = w.{field};')
        with group_claims(group):
            try:
                compile_source(changed)
            except AidError as ex:
                require(ex.code == 'E72', f'unexpected {ex.code} in the control')
                python = ex.counterexample
            else:
                raise ValueError('accepted a window that did not shrink')
        proc = subprocess.run(
            [RUST, 'check', '-', '--diagnostic-format=json', f'--group-claims={group}'],
            input=changed.encode(),
            capture_output=True,
            timeout=90,
        )
        require(proc.returncode == 1 and not proc.stdout, 'incorrect control status')
        error = json.loads(proc.stderr)
        require(error['code'] == 'E72', 'wrong Rust control diagnostic')
        # Execute the witnessed inputs in the model without the failed claims.
        good, bad = (compile_source(strip(src)) for src in (text, changed))
        for label, witness in (('Python', python), ('Rust', error['counterexample'])):
            require(witness['condition'] == 6 and witness['cause'] == 'false', 'wrong witness')
            inputs = {k: int(v) for k, v in witness['inputs'].items()}
            row = {'low': inputs['w.low'], 'high': inputs['w.high']}
            require(
                inputs['kind'] == kind and row['low'] < inputs['at'] < row['high'], 'wrong interval or kind'
            )
            args = [row, inputs['at'], kind]
            updated, unchanged = (run(m, 'refine', args) for m in (good, bad))
            require(
                updated['result'] == unchanged['result'] == 0
                and unchanged['objects']['w'] == row
                and updated['objects']['w'] == dict(row, **{field: inputs['at']}),
                'failed replay',
            )
            print(f'PASS {label} group={group} {field} E72 condition 6 replayed {inputs}', flush=True)


def paired(previous, candidate, samples):
    """Compare only complete, ungrouped Rust queries from the same fixture."""
    digest = '9c343aacd25089c9c4478f268066578bb07350039548e01bf979aa2698324557'
    require(sha256(previous).hexdigest() == digest, 'expected Rust refine from 2aea752, group 1')
    for data in (previous, candidate):
        require(
            data.count(b'(check-sat') == 8 and b'(set-option :timeout 5000)' in data,
            'different query budget in paired samples',
        )
        print('input', len(data), sha256(data).hexdigest(), flush=True)
    timings = [[], []]
    for i in range(samples + 2):
        for side in (0, 1) if i % 2 == 0 else (1, 0):
            data = (previous, candidate)[side]
            start = perf_counter_ns()
            standalone(data, [b'unsat'] * 8)
            elapsed = (perf_counter_ns() - start) / 1e6
            print(i, side, round(elapsed, 3), 8, flush=True)
            if i >= 2:
                timings[side].append(elapsed)
    for name, row in zip(('control', 'candidate'), timings, strict=True):
        print(
            f'{name} {samples} Rust group 1 median {median(row):.3f} ms '
            f'p95 {sorted(row)[ceil(0.95 * samples) - 1]:.3f} ms'
        )
    print(f'paired ratio {median(a / b for a, b in zip(*timings, strict=True)):.4f}', flush=True)


def check(root, samples, cross, previous=None):
    text = source(root, 'bracket')
    for group in (1, 8):
        with group_claims(group):
            _, proofs = compile_with_proofs(text)
        (proof,) = [p for p in proofs if p.procedure == 'refine']
        require(proof.conditions == 8, 'unexpected number of refine clauses')
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', 'refine', '--format', 'smt2', f'--group-claims={group}'],
            input=text.encode(),
            timeout=90,
        )
        for label, data in (('Python', proof.query.encode('ascii')), ('Rust', rust)):
            checks = [line for line in data.splitlines() if b' m0_1) (bvslt m0_0 ' in line]
            require(
                len(checks) == 1
                and b' m0_0) (bvslt ' in checks[0]
                and checks[0].count(b'(_ sign_extend 1)') == 6,
                'missing checked comparison',
            )
            info = timed(data, samples, 8 // group)
            print(f'PASS refine group={group} {label} {sha256(data).hexdigest()} {info}', flush=True)
        if group == 1 and previous:
            paired(previous.read_bytes(), rust, samples)
        controls(text, group)
    if cross:
        bare = strip(text)
        for target in TARGETS:
            full = checked_ir(text, compile_source(text, target), True)
            plain = checked_ir(bare, compile_source(bare, target), True)
            require(full == plain, 'claims changed raw LLVM IR')
            for level in range(4):
                require(
                    emit_bundle(full, target, level) == emit_bundle(plain, target, level), 'changed output'
                )
            print(
                f'PASS {target} exact frontend IR and O0-O3 IR, assembly and object after erasure',
                flush=True,
            )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('horizon', type=Path)
    parser.add_argument('--samples', type=int, default=5)
    parser.add_argument('--cross', action='store_true')
    parser.add_argument('--prior-rust', type=Path, help='local ungrouped refine SMT-LIB from 2aea752')
    args = parser.parse_args()
    require(args.samples > 0, 'expected a positive sample count')
    check(args.horizon, args.samples, args.cross, args.prior_rust)


if __name__ == '__main__':
    main()
