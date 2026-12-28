#!/usr/bin/env python3
"""Check retry facts and independent rejection coordinates in both front ends."""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from syntax import AidError
from test_retry_facts import edge_cases
from verification.frontend import OUT
from verification.proof import require
from verification.rust_frontend import Corpus


def masks():
    # Keep one bit outside the checked mask. The only possible indices are
    # zero and that bit's weight. Only weights below four fit the array.
    for width in (32, 64):
        for bit in range(width):
            for guard in (True, False):
                mask = (2**width - 1) ^ (1 << bit)
                condition = f'(x & {mask})'
                test = (
                    f'guard {condition}==0 else return 0;'
                    if guard
                    else f'do limit 2 {{}} when {condition}!=0 exhausted return 0;'
                )
                source = f'proc f(a:view<u32,4>,x:u{width})->u32 uses[read(a)]{{{test}return a[x];}}'
                yield source, 'OK' if bit < 2 else 'E24'


def compare(label, cases, rust):
    corpus = Corpus()
    for source, expected in cases:
        try:
            corpus.record(source)
        except AidError as ex:
            require(ex.code == expected, f'{ex} instead of {expected} in {source}')
        else:
            require(expected == 'OK', f'expected {expected} in {source}')
    print(f'PASS retry {label}: {len(corpus.cases)} cases, {dict(corpus.codes)}', flush=True)
    if rust:
        for mode in ('debug', 'release'):
            corpus.compare(OUT / mode / 'examples/check_corpus')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    compare('edges', edge_cases(), args.rust)
    compare('bit masks', masks(), args.rust)


if __name__ == '__main__':
    main()
