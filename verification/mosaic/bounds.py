"""Cross-check computed interval edges and the two reported Mosaic false rejections."""

from itertools import product
from pathlib import Path
import sys
from aidllvm import emit_bundle
from check import compile_source
from objectinfo import require
from verification.frontend import OUT, checked_ir
from verification.mosaic import case
from verification.proof_cases import reject
from verification.rust_frontend import Corpus
from test_computed_guards import computed_cases


def corpus_checks():
    corpus = Corpus()
    for source, status in computed_cases():
        corpus.add(source)
        require(corpus.cases[-1][2].split()[0] == status, 'unexpected result')
    for w, cmp, value, order in product(
        (32, 64), ('>', '<', '==', '!=', '>=', '<='), ('n', 'n&7', 'n+1', 'n*2', 'n >> 1'), (True, False)
    ):
        for test in (f'x {cmp} {value}', f'{value} {cmp} x'):
            body = f'guard {test} else return 0;' if order else f'if {test} {{return 0;}}'
            for expr in ('x-1', 'x+1', 'x+7', 'x*32'):
                corpus.add(
                    f'proc f(n:u{w},x:u{w})->u{w} uses[]{{guard n<32 else return 0;{body}return {expr};}}'
                )
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')


def shortened(text):
    old = '1..TRIES { reads(ready) > i => observed(ready, i - 1)'
    new = '0..TRIES - 1 { reads(ready) > i + 1 => observed(ready, i)'
    require(text.count(old) == 1, 'unexpected handoff prefix')
    return text.replace(old, new)


def verify(read):
    handoff = read('aid/handoff.aid')
    framing = read('aid/framing.aid')
    old = '    guard bytes >= 32 else return 0;\n'
    require(framing.count(old) == 1, 'unexpected header size check')
    less = framing.replace(old, '')
    extra = Corpus()
    earlier, opening = less.split('proc mos_open(')
    test = 'bytes >= 32 + 8 * count'
    require(opening.count(test) == 1, 'missing byte bound')
    reject(extra, earlier + 'proc mos_open(' + opening.replace(test, 'bytes >= 28 + 8 * count'), 'E16')
    reject(extra, read('aid/pixels.aid').replace('view<u32,64>', 'view<u32,65>', 1), 'E04')
    reject(extra, handoff, 'E07', 'wasm32')
    reject(
        extra,
        handoff.replace('TRIES: u32 = 4', 'TRIES: u32 = 0').replace('1..TRIES {', '0..TRIES - 1 {'),
        'E16',
    )
    for mode in ('debug', 'release'):
        extra.compare(OUT / mode / 'examples/check_corpus')
    for target in ('aarch64', 'riscv64', 'x86_64'):
        variants = []
        for text in (handoff, shortened(handoff)):
            mod = compile_source(text, target)
            variants.append(checked_ir(text, mod, True))
        require(variants[0] == variants[1], 'changing the proof bound changed IR')
        for level in range(4):
            require(
                emit_bundle(variants[0], target, level) == emit_bundle(variants[1], target, level),
                'changed object',
            )
        print(f'PASS {target}: handoff compact bound identical IR/assembly/objects O0-O3', flush=True)
    for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
        for text in (framing, less):
            module = compile_source(text, target)
            checked_ir(text, module, True)
        print(f'PASS {target}: original and shorter mos_open, both encoders', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 -m verification.mosaic.bounds AID-Mosaic')
    corpus_checks()
    verify(case(Path(sys.argv[1])))
