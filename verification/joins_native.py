#!/usr/bin/env python3
"""Execute every accepted two-field diamond in the native C ABI on Linux."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit
from audit import closed
from check import compile_source
from model import run
from verification.native import native_target
from verification.protocol import check_joins, check_receipts

# Each case has an SQ producer or a CQ consumer, followed by two expected final
# snapshots for x = 0 and x = 1. Guard words catch writes outside the borrowed row.
HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdatomic.h>

typedef _Atomic uint32_t cursor;
typedef uint32_t writer(uint32_t *, cursor *, uint32_t, uint32_t);
typedef uint32_t reader(const uint32_t *, cursor *, uint32_t, uint32_t);
typedef struct { uint32_t status, after, first, second; } End;
typedef struct { writer *post; reader *take; End expected[2]; } Case;
@DECLS@
static const Case cases[] = {
@DATA@
};

int main(void) {
    unsigned count = sizeof cases / sizeof cases[0];
    for (unsigned i = 0; i < count; ++i) {
        const Case *test = cases + i;
        for (unsigned x = 0; x < 2; ++x) {
            cursor index = UINT32_MAX;
            uint32_t buffer[] = {101, 90, 91, 102};
            uint32_t status = test->post ? test->post(buffer + 1, &index, 0, x)
                                         : test->take(buffer + 1, &index, 0, x);
            const End *expected = &test->expected[x];
            if (status != expected->status || atomic_load(&index) != expected->after ||
                buffer[0] != 101 || buffer[1] != expected->first ||
                buffer[2] != expected->second || buffer[3] != 102) {
                fprintf(stderr, "case %u, x=%u: status=%u cursor=%u row=%u,%u\n",
                        i, x, status, atomic_load(&index), buffer[1], buffer[2]);
                return 1;
            }
        }
    }
    printf("PASS %u programs, %u native paths\n", count, count * 2);
    return 0;
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='execute matched Rust IR from check_corpus')
    args = parser.parse_args()
    corpus = None
    if args.rust:
        from verification.rust_frontend import Corpus, OUT
        corpus = Corpus()
    target = native_target()
    sources, prototypes, rows = [], [], []

    def collect(source):
        module = corpus.record(source, target) if corpus else compile_source(source, target)
        name, = module.procs
        writer = name == 'join_test'
        symbol = f'case_{len(sources)}'
        if name not in ('join_test', 'receive'):
            raise RuntimeError(f'unexpected corpus signature: {name}')
        sources.append((name, symbol, None if corpus else module.ir))
        prototypes.append(f'extern {"writer" if writer else "reader"} {symbol};')
        snapshots = []
        cursor = 'tail' if writer else 'head'
        for x in (0, 1):
            arg = {'row': [90, 91], cursor: 0xffff_ffff, 'next': 0}
            result = run(module, name, [arg, x])
            record = result['slots']['q'] if writer else result['receipts']['c']
            values = [result['result'], record[cursor], *record['row']]
            snapshots.append('{' + ','.join(f'{v}u' for v in values) + '}')
        pointers = f'{symbol}, NULL' if writer else f'NULL, {symbol}'
        rows.append('{' + pointers + ', {' + ','.join(snapshots) + '}},')
        return module

    check_joins(collect)
    check_receipts(collect)
    if len(sources) != 3280:
        raise RuntimeError('unexpected number of accepted programs')
    raw = (corpus.compare(OUT / 'release/examples/check_corpus', keep_ir=True)
           if corpus else [source[2] for source in sources])
    units = []
    for (name, symbol, _), ir in zip(sources, raw, strict=True):
        if ir.count(f'@{name}(') != 1:
            raise RuntimeError(f'unexpected procedure count: {name}')
        units.append(ir.replace(f'@{name}(', f'@{symbol}('))
    with tempfile.TemporaryDirectory(prefix='aid-join-native-') as tmp:
        folder = Path(tmp)
        test = folder / 'cases.c'
        test.write_text(HARNESS.replace('@DECLS@', '\n'.join(prototypes))
                        .replace('@DATA@', '\n'.join(rows)), encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-c', test,
                        '-o', 'cases.o'], cwd=tmp, check=True, timeout=120)
        for opt in (0, 2):
            objects = []
            for start in range(0, len(units), 256):
                ir = '\n'.join(units[start:start + 256])
                data = emit(ir, target, 'obj', opt)
                closed(data)
                path = folder / f'{start}.o'
                path.write_bytes(data)
                objects.append(path)
            binary = folder / 'run'
            subprocess.run(['cc', 'cases.o', *objects, '-o', binary], cwd=tmp,
                           check=True, timeout=60)
            print(f'{target} O{opt}:', flush=True)
            subprocess.run([binary], cwd=tmp, check=True, timeout=60)


if __name__ == '__main__':
    main()
