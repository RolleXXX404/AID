#!/usr/bin/env python3
"""Compare the guest's AArch64 CQ poll with a four-snapshot specification."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from check import compile_source
from model import run
from syntax import AidError
from verification.contracts import declarations
from verification.frontend import checked_ir
from verification.proof import mismatch, require, z3_api
from verification.publication import instructions
from verification.retry_a64 import evaluate

EXAMPLE = ROOT / 'examples/systems/observe.aid'
TAILS = ('tail0', 'tail1', 'tail2', 'tail3')
INPUTS = ('head', *TAILS)


def bv(value):
    require(0 <= value < 2**32, 'not a 32-bit value')
    return f'(_ bv{value} 32)'


def expected():
    # The producer may change the tail independently between any two acquires.
    # An inconsistent positive distance is reported on the first observation.
    result, count = bv(0), bv(4)
    for i in reversed(range(4)):
        tail = TAILS[i]
        diff = f'(bvsub {tail} head)'
        ready = f'(ite (bvule {diff} {bv(16)}) {diff} {bv(17)})'
        result = f'(ite (= {tail} head) {result} {ready})'
        count = f'(ite (= {tail} head) {count} {bv(i + 1)})'
    return result, count


def translate(code):
    return evaluate(code, {'w1': 'head'}, TAILS)


def compare(lib, code):
    def check(expression, reference):
        spec = declarations(INPUTS, 32) + f'(define-fun expected () (_ BitVec 32) {reference})\n'
        return mismatch(lib, expression, spec=spec, inputs=INPUTS, bits=32)

    return tuple(check(a, b) for a, b in zip(translate(code), expected(), strict=True))


def verify_observer(lib, obj):
    code = instructions(obj, 'observe_cq')
    result, count = compare(lib, code)
    require(result is None, f'wrong observed distance: {result}')
    require(count is None, f'wrong acquire count: {count}')
    return code


def controls(lib, code):
    def changed(before, after):
        require(before in code, f'missing observer control {before}')
        bad = code.copy()
        bad[bad.index(before)] = after
        return bad

    for before, after, field in [
        ('mov w9, #17', 'mov w9, #16', 0),
        ('b.ne #40', 'b.eq #40', 1),
    ]:
        witness = compare(lib, changed(before, after))[field]
        require(witness, f'missed observer change {after}')
        print(f'PASS mutant A64 observe_cq {after}: SAT {witness}')
    for after in ('ldr w8, [x0]', 'ldar w8, [x1]', 'b #0', 'b #2'):
        try:
            translate(changed('ldar w8, [x0]', after))
        except ValueError:
            continue
        raise ValueError(f'accepted unexpected observer instruction {after}')
    print('PASS A64 observe_cq: four altered loads or branches rejected')


def source_controls(source):
    for edit, replacement in [
        ('when count == 0', 'when count != 0'),
        ('distance(acquire(tail), head)', 'distance(head, acquire(tail))'),
        ('limit ATTEMPTS', 'limit 3'),
        ('else -> 17;', 'else -> 16;'),
    ]:
        require(source.count(edit) == 1, 'observer fixture drift')
        bad = source.replace(edit, replacement)
        try:
            compile_source(bad)
        except AidError as ex:
            require(ex.code == 'E72', 'observer violation missed by contract')
            report = ex.counterexample
        else:
            raise ValueError(f'accepted incorrect observer {replacement}')
        head = int(report['inputs']['head'])
        tails = list(map(int, report['observations']['tail']))
        require(1 <= len(tails) <= 4, 'wrong observer trace length')
        # Replay against the unchanged helper and the rejected procedure's
        # body without its claims. Only real counterexamples pass this check.
        start = bad.index('    ensures [', bad.index('proc observe_cq'))
        end = bad.index('    let mut count', start)
        plain = bad[:start] + '{\n' + bad[end:]
        out = run(compile_source(plain), 'observe_cq', [{'reads': tails}, head])
        distance = next(((v - head) & 0xffff_ffff for v in tails if v != head), 0)
        expected_reads = next((i + 1 for i, t in enumerate(tails) if t != head), 4)
        require(int(report['result']) == out['result'] and out['events'] == [['acquire', 'tail']] * len(tails),
                'observer counterexample did not replay')
        require(out['result'] != min(distance, 17) or expected_reads != len(tails),
                'observer counterexample did not violate distance or read count')
    print('PASS observe_cq: replayed four rejected observer histories')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    source = EXAMPLE.read_text(encoding='ascii')
    ir = checked_ir(source, compile_source(source), args.rust)
    source_controls(source)
    lib = z3_api()
    for level in (1, 2, 3):
        code = verify_observer(lib, emit(ir, 'aarch64', 'obj', level))
        for name in ('distance', 'acquire count'):
            print(f'PASS A64 O{level} observe_cq {name} mismatch: UNSAT ({len(code)} instructions)')
        if level == 2:
            controls(lib, code)


if __name__ == '__main__':
    main()
