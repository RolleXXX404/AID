"""Verify Scan's locate function on a local fixture without running any external code."""

import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import re
from statistics import median
import subprocess
from time import perf_counter_ns

from aidllvm import emit_bundle, TARGETS
from check import compile_source, compile_with_proofs
from model import run
from mutation_model import arguments, confirm_violation
from objectinfo import require
from postcheck import group_claims
from solver_bridge import FP_CHECK, FP_CAST_CHECK
from syntax import AidError
from verification.frontend import ROOT, RUST, checked_ir


def source(folder, precision):
    def checked_file(stem, digest):
        data = (folder / 'src' / (stem + '.aid')).read_bytes()
        require(sha256(data).hexdigest() == digest, f'unexpected input {stem}')
        return data.decode('utf-8')

    types = checked_file('types', 'def48588df4e5c00f6610d05bd1ffd58fec4c92bd4071c037647201548d6be38')
    geometry = checked_file('geometry', 'db7d65194bfbaa58b23a8ef25ea7e743f1fb86930cce32d8fd0498da105ebd33')
    return (
        (ROOT / 'library/precision' / (precision + '.aid')).read_text('ascii')
        + types
        + geometry[geometry.index('proc locate(') :]
    )


def compare(text, tag, rounds):
    m, (proof,) = compile_with_proofs(text, 'wasm32')
    data = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'locate', '--format', 'smt2', '--target', 'wasm32'],
        input=text.encode(),
        timeout=60,
    )
    for lang, new in [('Python', proof.query.encode()), ('Rust', data)]:
        old = new.replace(FP_CAST_CHECK.encode(), FP_CHECK.encode())
        require(
            new.count(FP_CAST_CHECK.encode()) == 4 and old.count(FP_CHECK.encode()) == 4, 'wrong command'
        )
        require(
            new.replace(FP_CAST_CHECK.encode(), b'') == old.replace(FP_CHECK.encode(), b''),
            'different formulas',
        )
        print(
            tag,
            lang,
            'old',
            len(old),
            sha256(old).hexdigest(),
            'current',
            len(new),
            sha256(new).hexdigest(),
            flush=True,
        )
        if not rounds:
            continue
        timings = [[], []]
        incomplete = [[], []]
        for pair in range(rounds):
            for i in [pair % 2, 1 - pair % 2]:
                start = perf_counter_ns()
                reply = subprocess.check_output(['z3', '-in', '-smt2'], input=(old, new)[i], timeout=30)
                timings[i].append((perf_counter_ns() - start) / 1e6)
                answers = reply.split()
                require(len(answers) == 4 and set(answers) <= {b'unsat', b'unknown'}, repr(reply))
                if b'unknown' in answers:
                    incomplete[i].append((pair, ' '.join(x.decode() for x in answers)))
        for label, series, missing in zip(('previous', 'selected'), timings, incomplete, strict=True):
            print(
                tag,
                lang,
                label,
                'median_ms',
                median(series),
                'p95_ms',
                sorted(series)[ceil(0.95 * rounds) - 1],
                'samples',
                series,
                'fully proved',
                rounds - len(missing),
                'inconclusive',
                missing,
                flush=True,
            )
        require(not incomplete[1], f'inconclusive selected tactic on {tag} {lang}')
    require(list(m.exports) == ['locate'], 'wrong fixture')
    plain = re.sub(r'ensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    for target in TARGETS:
        left = checked_ir(text, compile_source(text, target), True)
        right = checked_ir(plain, compile_source(plain, target), True)
        require(left == right, 'changed source IR')
        for level in range(4):
            require(emit_bundle(left, target, level) == emit_bundle(right, target, level), 'changed target')
    print('PASS', tag, '16 builds, same raw/optimized IR, assembly and object without ensures', flush=True)


def controls(text, tag):
    for old, new, claim in [
        ('else return Position.Row;', 'else return Position.Tilt;', 1),
        ('else return Position.Tilt;', 'else return Position.Span;', 2),
        ('dst.base = i;', 'dst.base = 500;', 3),
        ('else return Position.Row;', 'else {dst.base=1;return Position.Row;}', 4),
    ]:
        changed = text.replace(old, new, 1)
        require(changed != text, 'missing control')
        plain = re.sub(r'ensures\s*\[.*?\](?=\s*\{)', '', changed, flags=re.S)
        unchecked_contract = compile_source(plain)
        for group in (1, 8):
            with group_claims(group):
                try:
                    compile_source(changed)
                except AidError as ex:
                    require(ex.code == 'E72', str(ex))
                    error = ex
                else:
                    raise ValueError('missed control')
                rust = subprocess.run(
                    [RUST, 'check', '-', '--diagnostic-format=json', f'--group-claims={group}'],
                    input=changed.encode(),
                    capture_output=True,
                    timeout=60,
                )
                require(rust.returncode == 1 and not rust.stdout, 'invalid Rust failure')
                report = json.loads(rust.stderr)
                require(report['code'] == 'E72', str(report))
                for frontend, example in [
                    ('Python', error.counterexample),
                    ('Rust', report['counterexample']),
                ]:
                    require(
                        example['condition'] == claim and example['cause'] == 'false', 'mismatched failure'
                    )
                    values = arguments(unchecked_contract.procs['locate'], example['inputs'], {})
                    trace = run(unchecked_contract, 'locate', values)
                    require(trace['result'] == int(example['result']), 'non-reproducible result')
                    diagnostic = AidError(error.token, 'E72', error.message)
                    diagnostic.counterexample = example
                    confirm_violation(changed, unchecked_contract, 'locate', diagnostic, values)
                    print(
                        'PASS',
                        tag,
                        frontend,
                        'group',
                        group,
                        'E72',
                        claim,
                        'pinned and replayed',
                        flush=True,
                    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument(
        '--pairs', type=int, default=0, help='also run the previous command in isolated Z3 processes'
    )
    args = parser.parse_args()
    require(0 <= args.pairs <= 50, 'expected 0..50 pairs')
    for tag in ('f32', 'f64'):
        text = source(args.scan, tag)
        compare(text, tag, args.pairs)
        controls(text, tag)


if __name__ == '__main__':
    main()
