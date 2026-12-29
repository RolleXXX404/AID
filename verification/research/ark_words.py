#!/usr/bin/env python3
"""Check Ark word specifications, displaced stores and independent manual controls."""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from aidllvm import emit_bundle
from check import compile_source
from model import run
from mutation_model import arguments
from objectinfo import require
from syntax import AidError
from test_history import without_contracts
from verification.aid_ark import MANIFEST
from verification.frontend import OUT
from verification.postconditions import rust
from verification.proof_cases import TARGET, reader, reject
from verification.rust_frontend import Corpus

TARGETS = ('aarch64', 'riscv64', 'x86_64', 'wasm32')


def offsets(corpus, source):
    corpus.record(source, TARGET)
    head = source[: source.index('{\n    for i')]
    for size in (12, 64):
        n = size - 4
        decl = head.replace('u64,12>', f'u64,{size}>').replace('u64,8>', f'u64,{n}>')
        # Constants in the specification and body are produced by independent
        # enumerations over destination and source indices, respectively.
        rules = [
            f'dst[{i}] == old(dst[{i}])' if i < 4 else f'dst[{i}] == src[{i - 4}]' for i in range(size)
        ]
        stores = [f'store dst[{i + 4}] = src[{i}];' for i in range(n)]
        header = decl + 'ensures [\n' + ',\n'.join(rules) + '\n] {\n'
        text = header + '\n'.join(stores) + f'\nreturn {n};}}'
        escaped = text.replace(stores[-1], f'store dst[{size}] = src[{n - 1}];')
        for target in TARGETS:
            module = corpus.record(text, target)
            loop = header + f'for i in 0..{n} {{store dst[i + 4] = src[i];}} return {n};}}'
            expanded = corpus.record(loop, target)
            require(module.ir == expanded.ir, 'shifted store IR differs from explicit copies')
            reject(corpus, loop.replace('i + 4', 'i + 5'), 'E24', target)
            reject(corpus, escaped, 'E24', target)
            data = list(range(n))
            output = run(module, 'shifted', [[255] * size, data])
            require(output['result'] == n and output['objects']['dst'] == [255] * 4 + data, 'shifted copy')
    print('PASS shifted: supplied source, same IR for 8/60 writes, four untouched cells, E24 at 12 and 64')


def check_word(edit, i):
    try:
        compile_source(edit, TARGET)
    except AidError as ex:
        require(ex.code == 'E72', str(ex))
        python = ex.counterexample
        position = ex.token.line, ex.token.col
    else:
        raise ValueError(f'accepted dropped operand at {i}')
    reply = json.loads(
        rust('check', '-', '--diagnostic-format=json', '--target', TARGET, expected=1, source=edit)
    )
    require(reply['code'] == 'E72' and (reply['line'], reply['column']) == position, 'diagnostic position')
    module = compile_source(without_contracts(edit), TARGET)
    for witness in (python, reply['counterexample']):
        require(witness['cause'] == 'false' and witness['condition'] == i + 1, 'incorrect word')
        require(witness.get('family') == {'binder': 'i', 'index': i}, 'incorrect family position')
        args = arguments(module.procs['stripe'], witness['inputs'], {})
        output = run(module, 'stripe', args)
        expected = [x ^ y ^ z for x, y, z in zip(*args[1:], strict=True)]
        actual = output['objects']['out']
        require(
            [k for k, (x, y) in enumerate(zip(actual, expected, strict=True)) if x != y] == [i],
            'bad replay',
        )


def formulations(source):
    source = source[source.index('proc stripe(') :]
    rules = [f'out[{i}] == (a[{i}] ^ b[{i}] ^ c[{i}])' for i in range(64)]
    rules.append('result == 512')
    spec = source.split('ensures [', 1)[1].split('] {', 1)[0]
    require(
        spec.split() == ', '.join(rules).split(),
        'generated equations differ from the supplied specification',
    )
    compact = source.replace(spec, '\n    all i in 0..64 { out[i] == (a[i] ^ b[i] ^ c[i]) }, result == 512\n')
    return source, compact


def stripe(corpus, source):
    source, compact = formulations(source)
    body = source[source.index('for i in 0..64') : source.index('return 512')].strip()
    require(body.count('store ') == 1, 'unexpected loop')
    stores = [f'store out[{i}] = a[{i}] ^ b[{i}] ^ c[{i}];' for i in range(64)]
    explicit = compact.replace(body, '\n'.join(stores))
    for target in TARGETS:
        left = corpus.record(source, target)
        family = corpus.record(compact, target)
        right = corpus.record(explicit, target)
        require(left.ir == family.ir == right.ir, f'changed IR: {target}')
        for opt in range(4):
            require(emit_bundle(left.ir, target, opt) == emit_bundle(right.ir, target, opt), 'changed code')
    print(
        'PASS stripe: 64 explicit claims vs all, original and explicit stores, 16 matching IR/assembly/object pairs',
        flush=True,
    )
    for i, store in enumerate(stores):
        check_word(explicit.replace(store, store.replace(f' ^ c[{i}]', '')), i)
        if i % 16 == 15:
            print(f'PASS dropped XOR operands 0..{i}, family indices, both encoders and witness replay', flush=True)


def main():
    if len(sys.argv) != 2:
        raise SystemExit('usage: ark_words.py AID-Ark-1.0')
    read = reader(Path(sys.argv[1]), MANIFEST)
    corpus = Corpus()
    offsets(corpus, read('experiments/shifted.aid'))
    stripe(corpus, read('aid/weave.aid'))
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')


if __name__ == '__main__':
    main()
