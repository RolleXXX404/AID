"""Replay and compare expanded families and a symbolic prefix on identical bodies."""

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
from verification.frontend import ROOT, RUST, checked_ir

sys.path.insert(0, str(ROOT / 'tests'))
from test_static_prefix import STATIC, VARIABLE, BAD_DEFINEDNESS, broken


def controls():
    for group in (1, 8):
        for i in range(9):
            text = broken(i) if i < 8 else BAD_DEFINEDNESS
            child = subprocess.run(
                [RUST, 'prove', '-', '--diagnostic-format=json', f'--group-claims={group}'],
                input=text.encode(),
                capture_output=True,
                timeout=60,
            )
            require(child.returncode == 1 and not child.stdout, 'Rust accepted an invalid family')
            error = json.loads(child.stderr)
            require(error['code'] == 'E72', str(error))
            point = error['counterexample']
            k = i if i < 8 else 0
            require(
                point['condition'] == k + 2 and point['family'] == {'index': k, 'binder': 'j'}, 'bad member'
            )
            require(point['cause'] == ('false' if i < 8 else 'undefined'), 'bad cause')
        print('PASS Rust group', group, '8 changed addresses and one undefined member', flush=True)


def machine():
    with group_claims(8), Session():
        for target in TARGETS:
            pair = [compile_with_proofs(src, target)[0] for src in (STATIC, VARIABLE)]
            raw = [checked_ir(src, m, True) for src, m in zip((STATIC, VARIABLE), pair, strict=True)]
            require(raw[0] == raw[1] and 'ordinal' not in raw[0], 'different raw IR')
            for level in range(4):
                first, second = (emit_bundle(x, target, level, no_builtins=True) for x in raw)
                require(
                    all(first[k] == second[k] for k in ('ir', 'asm', 'obj')), 'changed machine artifacts'
                )
                print(
                    'PASS pair',
                    target,
                    level,
                    len(first['obj']),
                    sha256(first['obj']).hexdigest(),
                    flush=True,
                )


def cost(n, samples):
    for profile, template in [('expanded', STATIC), ('symbolic', VARIABLE)]:
        src = template.replace('8', str(n))
        with group_claims(8):
            module, (proof,) = compile_with_proofs(src)
        require(
            proof.invariant_checks == 4 and proof.conditions == (n + 5 if profile == 'expanded' else 6),
            'different obligations',
        )
        rust = subprocess.check_output(
            [RUST, 'prove', '-', '--format=smt2', '--group-claims=8'], input=src.encode(), timeout=180
        )
        for label, script in [('Python', proof.query.encode()), ('Rust', rust)]:
            count = script.count(b'(check-sat')
            require(
                count == 4 + (ceil((n + 1) / 8) if profile == 'expanded' else 1), 'unexpected query count'
            )
            times = []
            for _ in range(samples):
                t = perf_counter_ns()
                result = subprocess.check_output(['z3', '-smt2', '-in'], input=script, timeout=180)
                times.append((perf_counter_ns() - t) / 1e6)
                require(result.split() == [b'unsat'] * count, f'{label} inconclusive family')
            print(
                'PASS',
                profile,
                n,
                label,
                proof.conditions,
                'claims',
                count,
                'queries',
                len(script),
                'bytes',
                sha256(script).hexdigest(),
                samples,
                'runs',
                f'median {median(times):.3f} ms',
                f'p95 {sorted(times)[ceil(0.95 * samples) - 1]:.3f} ms',
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=20)
    parser.add_argument('--lengths', type=int, nargs='+', default=[8, 64])
    args = parser.parse_args()
    require(args.samples > 0 and all(1 <= n <= 256 for n in args.lengths), 'invalid range')
    controls()
    machine()
    for n in args.lengths:
        cost(n, args.samples)


if __name__ == '__main__':
    main()
