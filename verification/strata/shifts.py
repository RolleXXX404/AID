"""Range precision, IR parity and unchanged lowering of a packed ordering key."""

import argparse
from itertools import product
from pathlib import Path

from abi import interface
from aidllvm import emit_bundle
from check import compile_source
from model import _invoke
from objectinfo import require
from syntax import AidError
from verification.frontend import OUT, checked_ir
from verification.rust_frontend import Corpus
from verification.strata import MANIFEST, TARGETS, case, check_files
from test_left_shift import cases


def controls(read):
    src = read('aid/dispatch.aid')
    anchor = '<< 2) |'
    require(src.count(anchor) == 1, 'unexpected dispatch implementation')
    alt = src.replace(anchor, '<< 2) +')
    corpus = Corpus()
    for target in TARGETS:
        for w in (32, 64):
            for text, expected in cases(w):
                try:
                    corpus.record(text, target)
                except AidError as ex:
                    require(ex.code == expected, 'wrong diagnostic')
                else:
                    require(expected is None, 'unproved source accepted')
        for s in (src, alt):
            corpus.record(s, target)
    for profile in ('release', 'debug'):
        corpus.compare(OUT / profile / 'examples/check_corpus')
    print('Outcomes', dict(corpus.codes), flush=True)
    return src, alt


def compare(read, src, alt):
    for target in TARGETS:
        left, right = [compile_source(s, target, loops='auto') for s in (src, alt)]
        require(interface(left) == interface(right), 'ABI changed')
        original = checked_ir(src, left, True)
        modified = checked_ir(alt, right, True)
        equal = []
        for level in range(4):
            a = emit_bundle(original, target, level)
            b = emit_bundle(modified, target, level)
            if a['obj'] == b['obj']:
                equal.append(level)
            if level == 3:
                check_files(
                    read,
                    target,
                    'dispatch',
                    {
                        'raw.ll': original.encode(),
                        'target.ll': a['ir'],
                        'module.s': a['asm'],
                        'module.o': a['obj'],
                    },
                )
        print(f'PASS {target} reference O3 hashes, identical OR/add objects at {equal}', flush=True)
    maximum = 2**32 - 1
    n = 0
    for args in product(
        (0, 1, 383, 384, 385, maximum),
        (0, 1, 766, 767, 768, maximum),
        (0, 1, 2, 3, maximum),
        (0, 1, 2, 3, maximum),
    ):
        q, d, i, t = args
        expected = 65535 if q > 384 or d >= 768 else 4 * (32 * q + d) + (i - t) % 4
        for module in (left, right):
            out = _invoke(module, 'rank_cost', list(args))
            require(out['result'] == expected, 'ranking no longer matches the integer reference')
        n += 1
    print(f'PASS both source bodies on {n} boundary inputs and independent integer reference')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    read = case(parser.parse_args().project)
    print('Strata SHA256SUMS', MANIFEST, flush=True)
    compare(read, *controls(read))


if __name__ == '__main__':
    main()
