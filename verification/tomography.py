"""Independent ordered-bin oracle and proof controls for the local tomography library."""

import argparse
from hashlib import sha256
import json
from math import ceil
from statistics import median
import subprocess
from time import perf_counter_ns

from check import compile_source, compile_with_proofs
import floatmath as fm
from model import run
from mutation_model import arguments
from objectinfo import require
from postcheck import group_claims
from syntax import AidError
from verification.frontend import ROOT, RUST

LIB = ROOT / 'library/tomography'
GEOMETRY = (LIB / 'geometry.aid').read_text('ascii')
FORWARD = (LIB / 'forward.aid').read_text('ascii')
INSIDE = '(detector[index] + weight * pixels[from+k]) + left * pixels[from+k+1]'
OUTSIDE = """    let last = at + 191;
    detector[last] = detector[last] + weight * pixels[from+191];"""


def source(width):
    return f'use f{width} as Real;\n' + GEOMETRY + FORWARD


def operators():
    # Keep both the ordered list of summands and the individual roundings.
    # A bin starts with its incoming value. Add one rounded product at a time.
    for offset in range(320):
        scatter = [[] for _ in range(512)]
        gather = [[] for _ in range(512)]
        for block in range(0, 192, 32):
            for lane in range(32):
                i = block + lane
                scatter[offset + i].append(('left', i))
                scatter[offset + i + 1].append(('right', i))
        gather[offset].append(('left', 0))
        gather[offset + 192].append(('right', 191))
        for k in range(191):
            gather[offset + k + 1] = [('right', k), ('left', k + 1)]
        require(scatter == gather, f'ordered products differ at offset {offset}')
    print(
        'PASS 320 offsets × 512 detector positions, exact order of separate multiply and add operations',
        flush=True,
    )


def plain_row(src):
    # Execute the rejected body with the same argument range, no claims
    # about numerical results and just the counter bound as invariant.
    start = src.index('internal proc deposit(')
    head = src[:start] + src[start : src.index('    requires')].removeprefix('internal ')
    body = src[src.index('    let left =') :]
    loop = body.index('invariant [')
    return (
        head
        + """{
    guard from <= 73536 else return 1;
    guard at > 0 else return 1;
    guard at <= 130880 else return 1;
"""
        + body[:loop]
        + 'invariant [k<=191'
        + body[body.index('] {', loop) :]
    )


def reference(x, y, start, at, a, w, j):
    def val(t):
        return fm.pack(t, w)

    def add(a, b):
        return fm.evaluate('+', w, a, b)

    def mul(a, b):
        return fm.evaluate('*', w, a, b)

    right = val(a)
    left = fm.evaluate('-', w, val(1), right)
    result = val(y[j])
    if at <= j <= at + 191:
        result = add(result, mul(right, val(x[start + j - at])))
    if at - 1 <= j < at + 191:
        result = add(result, mul(left, val(x[start + j - at + 1])))
    return result


def reproduce(example, condition, body, w):
    proc = body.procs['deposit']
    args = arguments(proc, example['inputs'], {})
    x, y, start, at, weight = args
    require(example['condition'] == condition and example['cause'] == 'false', 'wrong failed condition')
    step = example.get('phase') == 'invariant_step'
    if step:
        k = int(example['iteration'])
        require(example['family'] == dict(index=k, binder='j') and k < 191, 'wrong step')
        j = at + k
    elif condition == 2:
        j = example['family']['index']
    else:
        j = {4: at - 1, 5: at + 191}[condition]
    out = run(body, 'deposit', args)
    expected = reference(x, y, start, at, weight, w, j)
    actual = fm.pack(out['objects']['detector'][j], w)
    require(
        out['result'] == 0 and actual != expected, 'counterexample did not reproduce in source execution'
    )
    require(
        fm.unpack(actual, w) != fm.unpack(expected, w)
        and not (fm.evaluate('is_nan', w, actual) and fm.evaluate('is_nan', w, expected)),
        'no numerical mismatch',
    )
    return f'from={start} at={at} bin={j} weight={weight} expected={expected:#x} actual={actual:#x}'


def controls(w):
    text = source(w)
    row = (
        text[: text.index('// Return')]
        + text[text.index('internal proc deposit(') : text.index('internal proc project_pass')]
    )
    for kind, before, after, code, condition in [
        ('operator', 'weight * pixels[from+k]', '(weight - pixels[from+k])', 'E88', 2),
        ('neighbour', 'weight * pixels[from+k]', 'weight * pixels[from+k+1]', 'E88', 2),
        (
            'rounding',
            INSIDE,
            '(detector[index] + left * pixels[from+k+1]) + weight * pixels[from+k]',
            'E88',
            2,
        ),
        ('left', 'left * pixels[from];', 'weight * pixels[from];', 'E72', 4),
        ('right', 'weight * pixels[from+191];', 'left * pixels[from+191];', 'E72', 5),
        ('frame', OUTSIDE, OUTSIDE + '\n    detector[0] = 77.0;', 'E72', 2),
    ]:
        require(row.count(before) == 1, f'missing control {kind}')
        src = row.replace(before, after)
        body = compile_source(plain_row(src))
        try:
            compile_source(src)
        except AidError as ex:
            require(ex.code == code, f'{kind} Python: {ex}')
            py = ex.counterexample
        else:
            raise ValueError(f'Python accepted {kind}')
        rust = subprocess.run(
            [RUST, 'check', '-', '--diagnostic-format=json'],
            capture_output=True,
            input=src.encode(),
            timeout=90,
        )
        require(rust.returncode == 1 and not rust.stdout, f'Rust accepted {kind}')
        error = json.loads(rust.stderr)
        require(error['code'] == code, f'{kind} Rust: {error}')
        for who, example in [('Python', py), ('Rust', error['counterexample'])]:
            require((example.get('phase') == 'invariant_step') == (code == 'E88'), 'wrong phase')
            trace = reproduce(example, condition, body, w)
            print('PASS', f'f{w}', who, kind, code, trace, flush=True)


def measure(w, samples):
    """Whole proof costs. One fresh standalone Z3 process per procedure."""
    data = source(w).encode('ascii')
    with group_claims(8):
        _, proofs = compile_with_proofs(data.decode('ascii'), loops='keep')
    require(len(proofs) == 5 and sum(p.conditions for p in proofs) == 55, 'incomplete proof set')
    scripts = [[], []]
    totals = [[], []]
    for p in proofs:
        other = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', p.procedure, '--format', 'smt2', '--group-claims=8'],
            input=data,
            timeout=120,
        )
        for i, program in enumerate((p.query.encode(), other)):
            n = program.count(b'(check-sat')
            require(n == p.query.count('(check-sat'), 'different grouping')
            expected = [b'unsat'] * n
            if p.entry_requirements:
                expected[0] = b'sat'
            scripts[i].append((program, expected))
            print(
                f'f{w}',
                ('Python', 'Rust')[i],
                p.procedure,
                p.conditions,
                'claims',
                n,
                'queries',
                len(program),
                'bytes',
                sha256(program).hexdigest(),
                flush=True,
            )
    for pair in range(samples):
        for i in [pair % 2, 1 - pair % 2]:
            start = perf_counter_ns()
            for program, expected in scripts[i]:
                result = subprocess.check_output(['z3', '-in', '-smt2'], input=program, timeout=95)
                require(result.split() == expected, f'inconclusive replay: {result!r}')
            totals[i].append((perf_counter_ns() - start) / 1e6)
            print(f'f{w}', ('Python', 'Rust')[i], pair + 1, f'{totals[i][-1]:.3f} ms', flush=True)
    for i, values in enumerate(totals):
        size = sum(len(s) for s, _ in scripts[i])
        queries = sum(len(e) for _, e in scripts[i])
        print(
            f'PASS f{w}',
            ('Python', 'Rust')[i],
            queries,
            'queries',
            size,
            'bytes',
            f'median {median(values):.3f} ms p95 {sorted(values)[ceil(samples * 0.95) - 1]:.3f} ms',
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--controls', action='store_true')
    modes.add_argument('--samples', type=int)
    args = parser.parse_args()
    operators()
    for w in (32, 64):
        src = source(w)
        print(f'f{w} source', len(src), sha256(src.encode()).hexdigest(), flush=True)
        if args.controls:
            controls(w)
        elif args.samples is not None:
            require(args.samples > 0, 'expected a positive sample count')
            measure(w, args.samples)
        else:
            with group_claims(8):
                _, proofs = compile_with_proofs(src, loops='keep')
            print('PASS', [(p.procedure, p.conditions, len(p.query)) for p in proofs], flush=True)


if __name__ == '__main__':
    main()
