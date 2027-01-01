"""Differential checks for guarded operations at integer extremes and both edges."""

from itertools import combinations_with_replacement
from check import compile_source
from loopir import POLICIES
from model import run
from objectinfo import require
from proof_profile import Session
from syntax import AidError
from verification.frontend import OUT, checked_ir
from verification.rust_frontend import Corpus


def programs(w, signed):
    ty = ('i' if signed else 'u') + str(w)
    lo = -(1 << (w - 1)) if signed else 0
    hi = (1 << (w - int(signed))) - 1
    probes = sorted(
        {lo, lo + 1, lo + 2, 0, 1, 2, 3, 7, hi - 2, hi - 1, hi} | ({-1, -2, -3} if signed else set())
    )
    for left, right in combinations_with_replacement(probes, 2):
        for invert in (False, True):
            # Every critical point is in probes, so this oracle needs no
            # abstract interval transfer or signed representation trick.
            points = {x for x in probes if (left <= x <= right) != invert}
            if not points:
                continue
            zero = 0 in points
            overflow = signed and -1 in points
            ops = {
                'x+1': 'E16' if hi in points else 'OK',
                'x-1': 'E16' if lo in points else 'OK',
                'z/x': 'E17' if zero else 'E16' if overflow else 'OK',
                'z%x': 'E17' if zero else 'E16' if overflow else 'OK',
            }
            if signed:
                ops['-x'] = 'E16' if lo in points else 'OK'
            for action, expected in ops.items():
                for early in (False, True):
                    op = '!in' if invert != early else 'in'
                    condition = f'x {op} {left}..={right}'
                    body = f'if {condition} {{return 0;}}' if early else f'guard {condition} else return 0;'
                    source = f'proc f(x:{ty},z:{ty})->{ty} uses[]{{{body}return {action};}}'
                    yield source, expected, action, points, probes, lo if signed else hi


def evaluate(op, x, z):
    if op == '-x':
        return -x
    if op == 'x+1':
        return x + 1
    if op == 'x-1':
        return x - 1
    q = abs(z) // abs(x)
    if (x < 0) != (z < 0):
        q = -q
    return q if op == 'z/x' else z - q * x


def check_edges():
    for w in (32, 64):
        for signed in (False, True):
            corpus = Corpus()
            calls = 0
            for source, expected, action, points, probes, z in programs(w, signed):
                try:
                    m = corpus.record(source)
                except AidError as ex:
                    require(ex.code == expected, f'expected {expected}, got {ex} on {source}')
                else:
                    require(expected == 'OK', f'unsafe acceptance of {source}')
                    for x in probes:
                        actual = run(m, 'f', [x, z])
                        expected_value = evaluate(action, x, z) if x in points else 0
                        require(actual['result'] == expected_value, f'wrong result for {x} on {source}')
                        calls += 1
            print(
                'PASS',
                ('i' if signed else 'u') + str(w),
                dict(corpus.codes),
                calls,
                'executions',
                flush=True,
            )
            for profile in ('debug', 'release'):
                corpus.compare(OUT / profile / 'examples/check_corpus', batch_size=1024)


def loops():
    # A bound depending on an expanded index must not become one
    # invariant constant when compiling a retained LLVM loop.
    for expr in ('i..=16', '0..=i', 'i..=i', '3..5'):
        program = f"""proc f(n:u32)->u32 uses[]{{
            let mut k:u32=0;
            for i in 0..16 {{if n in {expr} {{k +%= 1;}}}}
            return k;
        }}"""
        for mode in POLICIES:
            m = compile_source(program, loops=mode)
            ir = checked_ir(program, m, True)
            if 'i' in expr:
                require('!llvm.loop' not in ir, 'expanded index mistaken for a loop constant')
            for n in range(18):
                expect = {
                    'i..=16': min(16, n + 1) if n <= 16 else 0,
                    '0..=i': max(0, 16 - n),
                    'i..=i': int(n < 16),
                    '3..5': 16 * int(n in (3, 4)),
                }
                require(run(m, 'f', [n])['result'] == expect[expr], 'wrong loop result')
        print('PASS loop', expr, len(POLICIES), 'policies', flush=True)


if __name__ == '__main__':
    with Session():
        loops()
        check_edges()
