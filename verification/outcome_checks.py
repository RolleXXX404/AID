#!/usr/bin/env python3
"""Check dual-frontend reachability against independent short-history oracles."""

from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from check import compile_source
from model import run
from mutation_model import trace
from mutation_sites import Body
from objectinfo import require
from proof_reports import outcomes
from syntax import AidError
from test_families import PREFIX
from test_outcomes import TWO, RETRY, check_examples, intervals
from verification.aid_ark import MANIFEST, TAG, inputs
from verification.proof_cases import reader


def verify(text, proc, *, codes=(), signals=()):
    data = outcomes(text, proc=proc, rust=True, codes=codes, signals=signals, budget_ms=300000)
    require(data['status'] == 'complete', data.get('reason', 'inconclusive'))
    require(data['other']['status'] == 'unreachable', 'unlisted return')
    mod = compile_source(text)
    check_examples(data, mod)
    n = 0
    for ask in data['probes']:
        if ask['status'] == 'reachable':
            require(set(ask['witnesses']) == {'python', 'rust'}, 'missing witness')
            n += 2
        else:
            require(ask['status'] == 'unreachable', 'missing proof')
    bounds = [intervals(r) if r['status'] == 'reachable' else None for r in data['results']]
    print(
        f'PASS {proc}: {len(data["probes"])} paired probes, {n} replayed models, extrema={bounds}',
        flush=True,
    )
    return mod, bounds


def short_cases():
    _, bounds = verify(RETRY, 'try_offer')
    require(bounds == [{'ready': (1, 4)}, {'ready': (4, 4)}], 'retry bounds')
    _, bounds = verify(TWO, 'io::get')
    require(
        bounds == [{'a': (1, 1), 'b': (0, 2)}, {'a': (1, 1), 'b': (2, 2)}, None],
        'gap and absent enum variant',
    )
    mod, bounds = verify(PREFIX, 'sample')
    oracle = [{'data': set(), 'meta': set()} for _ in range(3)]
    for history in product((0, 1, 2), repeat=5):
        k = next((i for i, x in enumerate(history[:4]) if x), None)
        code = 1 if k is None else 0 if history[k] == history[k + 1] else 2
        args = [dict(reads=list(history)), dict(reads=[0])]
        sample = trace(mod, 'sample', args)
        require(sample['result'] == code, 'wrong confirmation')
        oracle[code]['meta'].add(4 if k is None else k + 2)
        oracle[code]['data'].add(int(k is not None))
    require(
        bounds == [{s: (min(c), max(c)) for s, c in row.items()} for row in oracle], 'incorrect min/max'
    )
    print('PASS 243 confirmation histories')
    high = 2**64 - 1
    text = 'proc full(x:u64)->u64 uses[]{if x==0{return 0;}return 0xffff_ffff_ffff_ffff;}'
    _, bounds = verify(text, 'full', codes=[0, 1, high])
    require(bounds == [{}, None, {}], 'u64 truncation')


def ark(root):
    supplied = reader(root, MANIFEST)('aid/relay.aid')
    # The real user contract must reject every wrong condition. The three
    # intentionally weaker fixtures below exist solely to check the reporter.
    raw = Body(supplied, compile_source(supplied), 'deliver').interpreted_source(supplied)
    rows = (
        ('grant == 0', [(1, 4), (0, 0), (4, 4), (1, 4)], [2, 0]),
        ('grant != grant', [(1, 1), (0, 0), None, (1, 1)], [3, 3]),
        ('grant == grant', [None, (0, 0), (4, 4), None], [2, 2]),
        ('grant != 0', [None, (0, 0), (4, 4), (1, 4)], [3, 3]),
    )
    for i, (condition, expected, codes) in enumerate(rows):
        if i:
            try:
                outcomes(supplied.replace('grant == 0', condition), rust=True)
            except AidError as ex:
                require(ex.code == 'E72', 'original spec was not checked')
            else:
                raise ValueError('mutant was analyzed as a valid procedure')
        probe = supplied if not i else raw.replace('grant == 0', condition)
        mod, results = verify(probe, 'deliver', codes=range(4))
        require([r and r['ready'] for r in results] == expected, 'wrong Ark bounds')
        for stream, code in zip(([0] * 4, [0] * 3 + [TAG]), codes, strict=True):
            require(run(mod, 'deliver', inputs(TAG, stream))['result'] == code, 'wrong Ark trace')
        seen = [set() for _ in range(4)]
        for stream in product((0, TAG, TAG - 1, TAG + 16, TAG + 2**32), repeat=4):
            for status in (TAG, TAG + 2**32, TAG - 1):
                example = trace(mod, 'deliver', inputs(status, stream))
                seen[example['result']].add(len(example['acquire_order']))
        require([None if not s else (min(s), max(s)) for s in seen] == expected, 'enumeration mismatch')
    print('PASS Ark: 4 x 1875 histories, 8 exact traces, three E72 controls on the unchanged contract')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: outcome_checks.py AID-Ark-1.0')
    short_cases()
    ark(Path(sys.argv[1]))
