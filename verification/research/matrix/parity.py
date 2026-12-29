"""Exhaust equal-length axis substitutions and reproduce the unchecked-layout example."""

from collections import Counter
from itertools import product
import json
import re
import subprocess

from check import compile_source
from model import run
from objectinfo import require
from syntax import AidError
from verification.frontend import RUST, checked_ir

from .agreement import agree
from .execute import arguments
from .schedule import lower
from .test_matrix import CASES, DATA, ORIGINAL, negative


def grid():
    source = (CASES / 'matmul.aid').read_text()
    for word, n in product(('u32', 'u64'), (1, 2, 3, 4, 8)):
        base = source.replace('u32', word).replace('=4', f'={n}')
        for u, v, w, t in product('ijk', repeat=4):
            expr = f'a[{u},{v}] * b[{w},{t}]'
            yield (
                base.replace('a[i,k] * b[k,j]', expr),
                'OK' if (u, v, w, t) == ('i', 'k', 'k', 'j') else 'M04',
            )


def old_layout():
    spec = agree(ORIGINAL)
    text = lower(spec.law, 'serial')
    inputs = list(arguments(spec.law, DATA).values())
    matrix = re.sub(r'w\[([0-8])\]', lambda m: f'w[{(int(m[1]) % 3) * 3 + int(m[1]) // 3}]', text)
    # Both ordinary procedures allow postcondition access to y in this
    # historical comparison only. The matrix executable keeps write(y) alone.
    exact = [
        f'result == 0 => y[{d}] == ' + ' + '.join(f'x[{s}]*w[{s * 3 + d}]' for s in range(3))
        for d in range(3)
    ]

    def contract(src):
        return src.replace('write(y)', 'read(y), write(y)').replace(
            'ensures [', 'ensures [' + ',\n'.join(exact) + ','
        )

    for src, want in [(text, [20, 30, 10]), (matrix, [30, 10, 20]), (contract(text), [20, 30, 10])]:
        module = compile_source(src)
        checked_ir(src, module, True)
        values = run(module, 'transform', inputs)['objects']['y']
        require(values == want, 'transposed layout mismatch')
        print('ordinary', 'exact' if 'read(y)' in src else 'status', values, 'PASS')
    bad = contract(matrix)
    try:
        compile_source(bad)
    except AidError as ex:
        require(ex.code == 'E72' and ex.counterexample, 'expected a reachable counterexample')
        py = ex.counterexample
    else:
        raise ValueError('missed transposed access')
    proc = subprocess.run(
        [RUST, 'raw', '-', '--diagnostic-format=json'], capture_output=True, timeout=60, input=bad.encode()
    )
    require(proc.returncode == 1 and not proc.stdout, 'unexpected Rust code')
    rs = json.loads(proc.stderr)
    require(rs['code'] == 'E72', 'different diagnostic')
    a, b = compile_source(text), compile_source(matrix)
    for model in (py, rs['counterexample']):
        row = model['inputs']
        params = [
            [int(row.get(f'{v.name}[{i}]', 0)) for i in range(v.size)] for v in spec.law.views.values()
        ]
        first, second = (run(module, 'transform', params) for module in (a, b))
        require(
            first['result'] == second['result'] == 0 and first['objects']['y'] != second['objects']['y'],
            'false witness',
        )
    print('ordinary exact transposed E72, two witnesses replayed')


def main():
    old_layout()
    for name, cases in [('negative', negative()), ('axes', grid())]:
        counts = Counter()
        for text, expected in cases:
            try:
                ref = agree(text)
            except AidError as ex:
                require(ex.code == expected, f'expected {expected}, got {ex}')
                counts[ex.code] += 1
            else:
                require(expected == 'OK' and len(ref.cells) > 0, 'accepted invalid matrix')
                counts['OK'] += 1
        print('PASS', name, counts.total(), dict(sorted(counts.items())))
    print('exit 0')


if __name__ == '__main__':
    main()
