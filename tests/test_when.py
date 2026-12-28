"""Sorted alternatives, exhaustive closed codes and lazy effectful expressions."""

from pathlib import Path
import unittest

from check import compile_source
from model import run
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
WHEN = (EXAMPLES / 'when.aid').read_text(encoding='ascii')
ENUM = 'enum Op:u32{A=0;B=8;C=9;} '
EVAL = (
    ENUM
    + """proc f(k:Op)->u32 uses[]{let result:u32=when (k) {
    Op.A -> 2
    Op.B, Op.C -> 5
};return result;}"""
)
SNAP = """value class Lane(u32) in 0..4;
proc f(s:signal<u32>, t:signal<u32>)->u32 uses[acquire(s),acquire(t)]{
    return when (val v=acquire(s)) {is Lane -> v.value; else -> acquire(t);};
}"""
OPEN = 'proc f(x:u32)->u32 uses[]{return when(x){in 1..=4 -> 10; else -> 5;};}'
CONTRACT = """fn inc(x:u32)->u32 requires [x<100] ensures [result==x+1] = x+1;
proc f(n:u32)->u32 uses[] ensures [n<100=>result==n+1,n>=100=>result==0]{
    return when {n<100 -> inc(n); else -> 0;};
}"""


def when_cases():
    yield EVAL, 'OK'
    yield EVAL.replace('Op.B, ', ''), 'E92'
    yield EVAL.replace('Op.B, ', 'Op.A, '), 'E92'
    yield EVAL.replace('Op.B, ', '3, '), 'E92'
    yield EVAL.replace('k:Op', 'k:u32'), 'E55'
    yield EVAL.replace('Op.A -> 2', 'Op.A -> Op.A'), 'E55'
    yield EVAL.replace('Op.A -> 2', 'Op.A -> 4294967296'), 'E10'
    yield EVAL.replace('Op.A -> 2', 'Op.A -> x'), 'E13'
    yield SNAP, 'OK'
    yield SNAP.replace('v.value', 'acquire(s).value'), 'E91'
    yield SNAP.replace('else -> acquire(t);', ''), 'E92'
    yield SNAP.replace('val v', 'val s'), 'E11'
    yield SNAP.replace('is Lane ->', 'is Lane, 1 ->'), 'E92'
    yield SNAP.replace('else ->', 'is Lane -> 8; else ->'), 'E92'
    yield OPEN, 'OK'
    yield OPEN.replace('else -> 5;', '4 -> 8; else -> 5;'), 'E92'
    yield OPEN.replace('else -> 5;', 'else -> 5; 7 -> 8;'), 'E92'
    yield OPEN.replace('in 1..=4', 'in 2..2'), 'E92'
    yield OPEN.replace('else -> 5;', ''), 'E92'
    yield OPEN.replace('in 1..=4 -> 10; else -> 5;', ''), 'E92'
    yield CONTRACT, 'OK'
    yield CONTRACT.replace('n<100 ->', 'n<=100 ->'), 'E76'
    yield 'proc f(x:u32)->u32 uses[]{return when(x){1->when(x){1->7;else->0;};else->5;};}', 'OK'
    yield 'proc f(x:u32)->u32 uses[]{return when(x){else -> 1;};}', 'OK'
    yield 'proc f(x:u32)->u32 uses[]{return when{ x==0 -> 1; x==1 -> 2; else -> 9;};}', 'OK'
    yield 'proc f(x:u32)->u32 uses[]{return when{ x==0 -> 1; x==1 -> 2;};}', 'E92'
    yield (
        'proc f(x:u32)->u32 uses[]{return when(x){'
        + ''.join(f'{i}->0;' for i in range(32))
        + 'else->1;};}',
        'E92',
    )
    yield WHEN.replace('Mode.Inspect -> cancel q -> Route.Refused;', ''), 'E92'
    yield WHEN.replace('stage q[0] = 28;', ''), 'E37'
    yield WHEN.replace('stage q[0] = 29;', 'stage q[0]=28;'), 'E72'
    yield WHEN.replace('Mode.Inspect -> cancel q', 'Mode.Inspect -> publish q'), 'E31'
    yield (
        WHEN.replace('Mode.Inspect -> cancel q -> Route.Refused;', 'Mode.Inspect -> return Route.Refused;'),
        'E30',
    )
    yield (
        'proc f(c:receipt<u32,2>,x:u32)->u32 uses[read(c),consume(c) on 0]{let v=when(x){0->c[0];else->c[1];}; consume c->0;}',
        'E38',
    )
    yield (
        'proc f(c:receipt<u32,2>,x:u32)->u32 uses[read(c),consume(c) on 0]{let v=when(x){0->c[0];else->c[0];};let w=c[1]; consume c->0;}',
        'OK',
    )
    yield (
        ENUM
        + 'fn choose(x:Op)->u32=when(x){Op.A,Op.B->0;Op.C->1;};proc f(x:Op)->u32 uses[]{return choose(x);}',
        'OK',
    )
    yield ENUM + 'proc f(x:u32)->Op uses[]{return when(x){0->Op.A;1->Op.B;else->Op.C;};}', 'OK'


class WhenTests(unittest.TestCase):
    def test_controls(self):
        for i, (src, status) in enumerate(when_cases()):
            with self.subTest(case=i):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_numerical_and_resource_outcomes(self):
        m = compile_source(WHEN)
        for x in range(16):
            expected = 100 if x < 2 else 200 if x < 10 else x if x < 13 else 300
            self.assertEqual(run(m, 'classify_word', [x])['result'], expected)
        q = dict(row=[78], tail=5, next=6)
        for mode, word in [(1, 28), (2, 29), (4, 78)]:
            out = run(m, 'command', [q, mode])
            self.assertEqual(out['slots']['q']['row'], [word])
            self.assertEqual(out['slots']['q']['tail'], 5 if mode == 4 else 6)
        with self.assertRaises(ValueError):
            run(m, 'command', [q, 3])

    def test_lazy_evaluation_and_single_subject(self):
        m = compile_source(SNAP)
        for x in (0, 1, 3, 4, 0xFFFF_FFFF):
            snap = run(m, 'f', [x, 93])
            self.assertEqual(snap['result'], x if x < 4 else 93)
            self.assertEqual(snap['events'], [['acquire', 's']] + ([['acquire', 't']] if x >= 4 else []))
        self.assertEqual(m.ir.count('load atomic'), 2)

    def test_subjectless_and_exhaustive(self):
        m = compile_source(EVAL)
        for n in (0, 8, 9):
            self.assertEqual(run(m, 'f', [n])['result'], 2 if not n else 5)
        m = compile_source(CONTRACT)
        for n in (0, 1, 99, 100, 101):
            self.assertEqual(run(m, 'f', [n])['result'], n + 1 if n < 100 else 0)
