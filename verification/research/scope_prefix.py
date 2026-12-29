#!/usr/bin/env python3
"""Exercise explicit AID contracts with a search and an optional confirmation read."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from check import compile_source
from model import run
from objectinfo import require
from test_history import without_contracts
from verification.aid_scope import (
    ACCEPTED_TAG,
    early_exit,
    load_cases,
    reversed_reads,
    sample_args,
)
from verification.frontend import OUT
from verification.proof import z3_api
from verification.proof_cases import TARGET, prove, reject
from verification.rust_frontend import Corpus

LIMITS = 1, 4, 16, 32


def specification(source, limit):
    """Apply the experimental specification, independent of the body and retry guard."""
    text = source.split('proc distill')[0].replace('TRIES:u32 = 4;', f'TRIES:u32 = {limit};')
    low = text.index('reads(meta) >= 1')
    high = text.index('reads(clock) == 0 =>')
    guard = text.index('reads(clock) == 1 && reads(meta) > 2')
    end = text.index('published(out) => out.tag')
    rules = [
        f'reads(meta) >= 1 && reads(meta) <= {limit + 1} && reads(clock) <= 1',
        f'reads(clock) == 0 => reads(meta) <= {limit}',
        f'result == Readout.Busy => reads(clock) == 0 && reads(meta) == {limit} && observed(meta,{limit - 1}) == 0',
        ACCEPTED_TAG,
    ]
    earlier = [
        f'(reads(meta) > reads(clock) + {i + 1} => observed(meta,{i}) == 0)' for i in range(limit - 1)
    ]
    if earlier:
        rules.append(' && '.join(earlier))
    return text[:low] + ',\n        '.join(rules) + ',\n        ' + text[high:guard] + text[end:]


def controls(text, limit):
    corpus = Corpus()
    checked = corpus.record(text, TARGET)
    bare = without_contracts(text)
    require(checked.ir == compile_source(bare, TARGET).ir, 'proof changed IR')
    label = 8 << 32 | 3 << 24 | 2 << 16 | 1
    for trace, code in (([0] * limit, 1), ([0] * (limit - 1) + [label, label], 0), ([label, label + 1], 4)):
        result = run(checked, 'sample', sample_args(trace))
        require(result['result'] == code, 'wrong outcome')
        events = [e[1] for e in result['events'] if e[0] == 'acquire']
        expected = ['meta'] * (limit if code != 4 else 1)
        if code != 1:
            expected += ['clock', *'pqrsuv', 'meta']
        require(events == expected, 'unexpected order')
    for edit in (early_exit, reversed_reads):
        witness = reject(corpus, edit(text), 'E72')
        require(witness['cause'] == 'false', 'undefined control')
    corpus.compare(OUT / 'release/examples/check_corpus')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scope', type=Path)
    parser.add_argument('--export', type=Path, help='new directory for generated SMT-LIB files')
    args = parser.parse_args()
    source = load_cases(args.scope)[0]['reader']
    if args.export:
        if args.export.resolve().is_relative_to(args.scope.resolve()):
            parser.error('write outside the case')
        args.export.mkdir()
    solver = z3_api()
    for limit in LIMITS:
        text = specification(source, limit)
        data = prove(solver, text)['sample']
        for encoder, query in data.items():
            n = query.count(b'(check-sat')
            print(f'PASS {encoder} {limit} attempts: {len(query)} bytes, {n} claims', flush=True)
            if args.export:
                with (args.export / f'{encoder}-{limit}.smt2').open('xb') as f:
                    f.write(query)
        controls(text, limit)
        print(
            f'PASS {limit}: last success, exhausted, changed, early exit and order rejection; same IR',
            flush=True,
        )


if __name__ == '__main__':
    main()
