"""Replay both signed division proof plans against the same formula and fixed timeout."""

import argparse
from hashlib import sha256
import json
from math import ceil
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

from aidllvm import TARGETS, emit_bundle
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from solver_bridge import DIVISION_CHECK, TIMEOUT_MS
from syntax import AidError
from verification.frontend import ROOT, RUST

sys.path.insert(0, str(ROOT / 'tests'))
from test_signed_queries import example


def compare(samples):
    text = example(64, '%')
    _, (proof,) = compile_with_proofs(text)
    rust = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'residue64', '--format', 'smt2'], input=text.encode(), timeout=60
    )
    for name, current in [('Python', proof.query.encode()), ('Rust', rust)]:
        previous = current.replace(DIVISION_CHECK.encode(), b'(check-sat)')
        require(
            current.count(DIVISION_CHECK.encode()) == 2 and previous.count(b'(check-sat)') == 2,
            'wrong plan',
        )
        require(
            previous.replace(b'(check-sat)', DIVISION_CHECK.encode()) == current,
            'different definitions or query order',
        )
        require(f'(set-option :timeout {TIMEOUT_MS})'.encode() in previous, 'wrong timeout')
        for label, script in [('previous', previous), ('current', current)]:
            print(name, label, len(script), 'bytes, two queries', sha256(script).hexdigest(), flush=True)
        order = [('previous', previous), ('current', current)]
        elapsed = {label: [] for label, _ in order}
        for i in range(samples):
            for label, script in order if i % 2 == 0 else reversed(order):
                start = perf_counter_ns()
                res = subprocess.run(['z3', '-smt2', '-in'], input=script, capture_output=True, timeout=20)
                ms = (perf_counter_ns() - start) / 1e6
                require(res.returncode == 0 and not res.stderr, 'unusable diagnostic comparison')
                response = res.stdout.split()
                print(name, label, f'{ms:.3f} ms', *map(bytes.decode, response), flush=True)
                if label == 'previous' and b'unknown' in response:
                    require(
                        len(response) == 2 and set(response) <= {b'unknown', b'unsat'},
                        'unexpected historical reply',
                    )
                    continue
                require(response == [b'unsat', b'unsat'], 'unproved signed operation')
                elapsed[label].append(ms)
        for label, times in elapsed.items():
            if times:
                print(
                    name,
                    label,
                    len(times),
                    'complete of',
                    samples,
                    'median',
                    round(median(times), 3),
                    'p95',
                    round(sorted(times)[ceil(0.95 * len(times)) - 1], 3),
                    'ms',
                    flush=True,
                )
            else:
                print(name, label, 'UNKNOWN, no historical proof', flush=True)


def controls():
    for w in (32, 64):
        for op in ('/', '%'):
            text = example(w, op)
            wrong = text.replace('=> result == a', '=> a != 7 || d != 3 || result != a')
            for size in (1, 8):
                with group_claims(size):
                    m, (proof,) = compile_with_proofs(text)
                    require(proof.query.count(DIVISION_CHECK) == (2 if size == 1 else 1), 'lost assertion')
                    try:
                        compile_with_proofs(wrong)
                    except AidError as ex:
                        require(ex.code == 'E72' and ex.counterexample['condition'] == 2, 'wrong refusal')
                        location = (ex.token.line, ex.token.col)
                        expected = ex.counterexample['inputs']
                    else:
                        raise ValueError('accepted false identity')
                cmd = [RUST, 'prove', '-', f'--group-claims={size}', '--diagnostic-format=json']
                other = subprocess.check_output(
                    [*cmd, '--format', 'smt2', '--proc', 'residue64'], input=text.encode(), timeout=60
                )
                require(
                    other.count(DIVISION_CHECK.encode()) == proof.query.count(DIVISION_CHECK),
                    'Rust strategy',
                )
                failed = subprocess.run(cmd, input=wrong.encode(), capture_output=True, timeout=60)
                require(failed.returncode == 1 and not failed.stdout, 'missing rejection')
                info = json.loads(failed.stderr)
                require(
                    (info['code'], info['line'], info['column']) == ('E72', *location)
                    and info['counterexample']['inputs'] == expected == {'a': '7', 'd': '3'},
                    'witness mismatch',
                )
                print(
                    'PASS',
                    w,
                    op,
                    size,
                    'Python and Rust',
                    len(proof.query),
                    len(other),
                    'bytes, E72',
                    *location,
                    'a=7 d=3',
                    flush=True,
                )
            # Removing proof-only statements leaves a separately checked
            # executable with an identical body. Compare every artifact.
            bare = text[: text.index('    ensures')] + text[text.index('{') :]
            for target in TARGETS:
                a, _ = compile_with_proofs(text, target)
                b, _ = compile_with_proofs(bare, target)
                ir = a.ir
                require(ir == b.ir, 'raw LLVM changed')
                require(
                    subprocess.check_output(
                        [RUST, 'raw', '-', '--target', target], input=text.encode(), timeout=60
                    )
                    == ir.encode(),
                    'different independent IR',
                )
                for level in range(4):
                    require(
                        emit_bundle(ir, target, level) == emit_bundle(b.ir, target, level),
                        'changed machine code',
                    )
            print('PASS', w, op, '16 identical IR, assembly and object triples', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=20)
    opts = parser.parse_args()
    require(1 <= opts.samples <= 100, 'expected 1..100 samples')
    with Session():
        controls()
        compare(opts.samples)
