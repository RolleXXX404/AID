"""Reconcile per-site bounds with the independent Rust checker and real pixel data."""

import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from abi import interface
from aidllvm import TARGETS, emit
from check import compile_source, compile_with_proofs
from costs import report
from model import run
from objectinfo import require
from verification.blocks import checked
from verification.c11 import exercise
from verification.frontend import ROOT, RUST
from verification.native import native_target


COUNT = 384 * 216
SAMPLE = (ROOT / 'examples/systems/compute.aid').read_text('ascii')
CASES = {
    'range': 'c35808f3eab9c66084478e7c9df179438aa4465943fb448cee10d9ec781b9317',
    'budget': 'a633724be1d596949e1a1cf692740ef9a630421a7fcb689d13b974a5f0467cd7',
}


def compare(src, selected=None, *, error=None):
    args = ['cost', '-', '--diagnostic-format=json', '--format', 'json']
    if selected:
        args += ['--proc', selected]
    reference = None
    for tool in ([sys.executable, '-B', ROOT / 'aid'], [RUST]):
        p = subprocess.run([*tool, *args], input=src.encode(), capture_output=True, timeout=90)
        if error:
            require(p.returncode == 1 and not p.stdout, 'expected a budget diagnostic')
            value = json.loads(p.stderr)
            require(value['code'] == error, 'unexpected diagnostic')
        else:
            require(not p.returncode and not p.stderr, f'cost failed {p.stderr[:320]!r}')
            value = json.loads(p.stdout)
        if reference is None:
            reference = value
        else:
            require(value == reference, f'cost reports differ: {reference!r} vs {value!r}')
    return reference


def source_case(folder, name):
    raw = (folder / 'tests' / f'{name}.aid').read_bytes()
    require(sha256(raw).hexdigest() == CASES[name], f'expected pinned Glow {name}.aid')
    return raw.decode('utf-8')


def reports():
    """Cost metadata, full source spans and contributing notes in both Rust builds."""
    sys.path.insert(0, str(ROOT / 'tests'))
    from diagnostics import diagnostic
    from syntax import AidError
    from test_chunks import PAGES, BORROW
    from test_costs import NESTED, cases
    from test_edit_blocks import MODULE
    from test_functions import budget_cases
    from test_invariants import COUNT as counter
    from test_workspaces import WORK

    ordered = [
        PAGES,
        BORROW,
        WORK,
        MODULE,
        counter,
        SAMPLE,
        'module heavy {' + NESTED.replace('proc tile', 'pub proc tile') + '}',
    ]
    accepted = denied = 0
    for src, want in [*cases(), *budget_cases(), *((s, 'OK') for s in ordered)]:
        if want not in ('OK', 'E79', 'E80'):
            continue
        try:
            expected = report(compile_source(src))
        except AidError as ex:
            require(ex.code == want, 'unexpected Python refusal')
            expected = json.loads(diagnostic(Path('-'), src, ex, 'json'))
            denied += 1
        else:
            require(want == 'OK', 'unexpected acceptance of an excessive budget')
            accepted += 1
        for binary in (RUST, RUST.parent.parent / 'debug' / RUST.name):
            task = subprocess.run(
                [binary, 'cost', '-', '--diagnostic-format=json'],
                capture_output=True,
                timeout=60,
                input=src.encode(),
            )
            good = want == 'OK'
            require(
                task.returncode == int(not good) and not (task.stderr if good else task.stdout),
                f'unexpected result from {binary.name}',
            )
            require(
                json.loads(task.stdout if good else task.stderr) == expected, 'budget metadata mismatch'
            )
    print(
        f'PASS debug and release {accepted} identical cost reports and {denied} identical full E79/E80 diagnostics',
        flush=True,
    )


def timing(function, n):
    times = []
    for i in range(n + 1):
        begin = perf_counter_ns()
        answer = function()
        if i:
            times.append((perf_counter_ns() - begin) / 1e6)
    stats = dict(
        samples=n, median_ms=round(median(times), 3), p95_ms=round(sorted(times)[ceil(0.95 * n) - 1], 3)
    )
    return answer, stats


def benchmark(text, proc, args, samples, *, expected):
    (module, proofs), analysis = timing(lambda: compile_with_proofs(text), samples)
    (cost,) = report(module, proc)
    answer, interpret = timing(lambda: run(module, proc, args, collect_events=False), samples)
    (pixels,) = answer['objects'].values()
    require(answer['result'] == 0 and pixels == expected, 'unexpected word in output')
    require(args[0] == [0] * COUNT, 'input snapshot modified')
    print(
        json.dumps(
            dict(
                procedure=proc,
                profile=cost['profile'],
                calls=cost['calls'],
                steps=cost['steps'],
                smt_bytes=sum(len(p.query) for p in proofs),
                queries=sum(p.query.count('(check-sat') for p in proofs),
                python_check=analysis,
                python_run=interpret,
                pixels=len(pixels),
            )
        ),
        flush=True,
    )


def glow(folder, n):
    for name, proc, error, argc in [('range', 'fill', 'E80', 1), ('budget', 'render', 'E79', 2)]:
        text = source_case(folder, name)
        denial = compare(text, error=error)
        print(json.dumps(denial), flush=True)
        if name == 'budget':
            require([r['line'] for r in denial['notes']] == [18, 12], 'missing site explanation')
        # Only the public entry needs the larger budget.
        before, uses, rest = text.rpartition('uses [')
        require(uses and before.count('proc ') > 0, 'missing entry uses clause')
        program = before + uses + 'compute, ' + rest
        (row,) = compare(program, proc)
        require(row['calls'] == (83160 if argc == 2 else 0), 'wrong frame bound')
        require(row['steps'] == (83160 if argc == 2 else COUNT), 'wrong amount of traversal work')
        checked(program, 'wasm32', 'keep')
        benchmark(program, proc, [[0] * COUNT, 0][:argc], n, expected=[0xFF0000FF] * COUNT)


def machine():
    host = native_target()
    smaller = SAMPLE.replace('384;', '128;').replace('82944;', '27648;')
    for target in TARGETS:
        module, ir, _ = checked(SAMPLE, target, 'keep')
        _, explicit, _ = checked(smaller, target, 'keep')
        _, regular, _ = checked(smaller.replace('compute, ', ''), target, 'keep')
        require(regular == explicit, 'profile changed IR')
        with TemporaryDirectory() as work:
            folder = Path(work)
            (folder / 'paint.h').write_text(interface(module, 'target-c'), encoding='ascii')
            obj = folder / 'checked.o'
            for level in range(4):
                require(
                    emit(regular, target, 'obj', level) == emit(explicit, target, 'obj', level),
                    'profile changed object',
                )
                obj.write_bytes(emit(ir, target, 'obj', level))
                exercise(folder, target, [obj], True, host, driver=Path(__file__).with_suffix('.c'))
                print(
                    f'PASS {target} O{level} {COUNT} pixels and 2 sentinels, smaller profile pair byte-identical',
                    flush=True,
                )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--glow', type=Path)
    cli.add_argument('--cross', action='store_true')
    cli.add_argument('--reports', action='store_true', help='compare both Rust profiles on the cost corpus')
    cli.add_argument('--samples', type=int, default=1)
    options = cli.parse_args()
    require(1 <= options.samples <= 100, 'expected 1..100 timings')
    if options.reports:
        reports()
    require(compare(SAMPLE) == report(compile_source(SAMPLE)), 'cost of example')
    compare(SAMPLE.replace('compute, ', ''), error='E79')
    namespaced = (
        'module graphics {' + SAMPLE.replace('compute, ', '').replace('proc paint', 'pub proc paint') + '}'
    )
    compare(namespaced, error='E79')
    colors = [
        0xFF000000 | (((x ^ y) & 255) << 16) | (y << 8) | (x & 255) for y in range(216) for x in range(384)
    ]
    benchmark(SAMPLE, 'paint', [[0] * COUNT], options.samples, expected=colors)
    if options.glow:
        glow(options.glow, options.samples)
    if options.cross:
        machine()


if __name__ == '__main__':
    main()
