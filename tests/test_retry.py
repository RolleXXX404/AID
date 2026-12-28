"""Finite retries with an explicit terminal path after the last true test."""

from itertools import product
from pathlib import Path
import unittest

from abi import describe
from check import compile_source
from model import run
from syntax import AidError

RETRY = (Path(__file__).resolve().parents[1] / 'examples/systems/retry.aid').read_text(encoding='ascii')
SIMPLE = (
    'proc f(n:u32)->u32 uses[]{let mut k:u32=0;do {k+=1;} when k<n limit 3 exhausted return 9;return k;}'
)
OFFER = dict(row=[88], tail=0xFFFF_FFFF, next=0)


def retry_cases():
    yield SIMPLE, 'OK'
    yield SIMPLE.replace(' limit 3', ''), 'E99'
    yield SIMPLE.replace(' limit 3', ' limit 0'), 'E99'
    yield SIMPLE.replace(' limit 3', ' limit 257'), 'E99'
    yield SIMPLE.replace('do {', 'do limit 2 {'), 'E99'
    yield SIMPLE.replace(' exhausted return 9;', ''), 'E99'
    yield SIMPLE.replace('exhausted return 9;', 'exhausted {}'), 'E36'
    yield SIMPLE.replace('k<n', 'k'), 'E12'
    yield SIMPLE.replace('k+=1;', 'k+=1;let local=k;').replace('when k<n', 'when local<n'), 'OK'
    yield SIMPLE.replace('k+=1;', 'k+=1;let local=k;').replace('return k;', 'return local;'), 'E13'
    yield SIMPLE.replace('k+=1;', 'k+=1;let local=k;').replace('return 9;', 'return local;'), 'E13'
    yield SIMPLE.replace('k+=1;', 'k+=1;if k==2 {return 6;}'), 'OK'
    yield SIMPLE.replace('k+=1;', 'k+=1;do limit 2 {k+=1;} when k<3 exhausted return 7;'), 'OK'
    yield SIMPLE.replace('k+=1;', 'for i in 0..4{k+=1;}'), 'OK'
    yield SIMPLE.replace('k+=1;', 'k=0xffff_ffff;k+=1;'), 'E16'
    yield SIMPLE.replace('limit 3', 'limit 1'), 'OK'
    yield SIMPLE.replace('limit 3', 'limit 256'), 'OK'
    yield RETRY.replace('cancel q -> Offer.Busy;', 'return Offer.Busy;'), 'E30'
    yield RETRY.replace('cancel q -> Offer.Busy;', 'cancel q -> Offer.Sent;'), 'E33'
    yield RETRY.replace('let current =', 'stage q[0]=0;let current ='), 'E35'
    yield RETRY.replace('result == 5', 'result == 4'), 'E72'
    yield RETRY.replace('count < need', 'count <= need'), 'E72'
    yield (
        (
            'proc f(a:slot<u32,1>,b:receipt<u32,1>,n:u32)->u32 '
            'uses[publish(a) on 0,read(b),consume(b) on 0] ordered[a,b]{'
            'do {let payload=b[0];} when n==1 limit 3 exhausted finish[cancel a,retain b]->1; '
            'stage a[0]=n;finish[publish a,consume b]->0;}'
        ),
        'OK',
    )
    yield (
        (
            'proc f(a:slot<u32,1>,b:receipt<u32,1>,n:u32)->u32 '
            'uses[publish(a) on 0,read(b),consume(b) on 0] ordered[a,b]{'
            'do {let payload=b[0];} when n==1 limit 3 exhausted finish[retain b,cancel a]->1; '
            'stage a[0]=n;finish[publish a,consume b]->0;}'
        ),
        'E61',
    )
    yield (
        (
            'record C{x:u32;}proc f(c:own C,n:u32)->u32 uses[read(c),write(c)]{'
            'do {edit c as w{w.x+%=1;}} when n>0 limit 2 exhausted {drop c;return 0;}drop c;return 1;}'
        ),
        'OK',
    )
    yield (
        (
            'record C{x:u32;}proc f(c:own C,n:u32)->u32 uses[read(c),write(c)]{'
            'do {edit c as w{w.x=w.x+%1;}} when n>0 limit 2 exhausted {drop c;return 0;}drop c;return 1;}'
        ),
        'OK',
    )
    yield (
        (
            'record C{x:u32;}proc f(c:own C,n:u32)->u32 uses[read(c)]{'
            'do {let k=c.x;} when k>0 limit 2 exhausted return 0;drop c;return 1;}'
        ),
        'E96',
    )


class RetryTests(unittest.TestCase):
    def test_controls(self):
        for i, (src, status) in enumerate(retry_cases()):
            with self.subTest(case=i):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_all_ready_paths(self):
        m = compile_source(RETRY)
        self.assertEqual(m.ir.count('load atomic'), 4)
        for readings in product((0, 1, 0xFFFF_FFFF), repeat=4):
            k = next((i + 1 for i, value in enumerate(readings) if value), 0)
            out = run(m, 'try_offer', [OFFER, {'reads': list(readings[: k or 4])}, 7])
            self.assertEqual(out['variant'], 'Offer.Sent' if k else 'Offer.Busy')
            self.assertEqual(out['slots']['q'], dict(row=[7], tail=0, next=0) if k else OFFER)
            trace = [['acquire', 'ready']] * (k or 4)
            self.assertEqual(
                out['events'],
                trace + ([['write', 'q', 0], ['release', 'q', 0]] if k else [['cancel', 'q']]),
            )
        for reads in ([], [0], [0, 0, 0], [False], [1 << 32], [-1], 'bad'):
            with self.assertRaises(ValueError):
                run(m, 'try_offer', [OFFER, {'reads': reads}, 7])

    def test_attempt_semantics_and_report(self):
        m = compile_source(RETRY)
        for n in (0, 1, 2, 3, 4, 5, 6, 0xFFFF_FFFF):
            self.assertEqual(run(m, 'attempts', [n])['result'], max(1, n) if n <= 4 else 5)
        for item in describe(m)['procedures']:
            (info,) = item['retries']
            self.assertEqual((info['minimum_attempts'], info['maximum_attempts']), (1, 4))
            self.assertTrue(info['repeat_when'])

    def test_early_return_stops_observations(self):
        src = 'proc f(s:signal<u32>)->u32 uses[acquire(s)]{do {let x=acquire(s);if x==7{return 7;}} when x>1 limit 4 exhausted return 9;return 1;}'
        m = compile_source(src)
        for values, want in [([7], 7), ([8, 7], 7), ([8, 9, 0], 1), ([8] * 4, 9)]:
            out = run(m, 'f', [{'reads': values}])
            self.assertEqual((out['result'], len(out['events'])), (want, len(values)))
