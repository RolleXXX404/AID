"""The mapped-ring adapter uses only the N=8 client side of the protocol."""

from itertools import product
from pathlib import Path
import unittest

from check import compile_source
from model import run
from syntax import AidError

OBSERVE = (Path(__file__).resolve().parents[1] / 'examples/systems/observe.aid').read_text(encoding='ascii')
U32 = (1 << 32) - 1
CHOICE = """proc choose(s:signal<u32>, a:signal<u32>, b:signal<u32>)->u32
uses [acquire(s), acquire(a), acquire(b)]
ensures [reads(s)==1,
         observed(s,0)==0 => reads(a)==0 && reads(b)==0 && result==42,
         observed(s,0)==1 => reads(a)==1 && reads(b)==0 && result==observed(a,0),
         observed(s,0)>1 => reads(a)==0 && reads(b)==1 && result==observed(b,0)] {
    let mut x:u32=0;
    when (val n = acquire(s)) {
        0 -> {x=42;}
        1 -> {let k=acquire(a); x=k;}
        else -> return acquire(b);
    }
    return x;
}"""
GUARDED = (
    CHOICE[: CHOICE.index('    when')]
    + """    let n=acquire(s);
    if n==0 {x=42;} else {guard n==1 else return acquire(b);let k=acquire(a);x=k;}
    return x;
}"""
)


class ClientTests(unittest.TestCase):
    def test_distance_and_count_with_wrap(self):
        module = compile_source(OBSERVE)
        self.assertEqual(list(module.exports), ['observe_cq'])
        self.assertEqual(len(module.exports['observe_cq'].ensures), 9)
        self.assertEqual(module.ir.count('load atomic'), 4)
        for head in (0, 1, 0x7FFF_FFFF, U32 - 3, U32):
            for distances in product((0, 1, 16, 17, U32), repeat=4):
                first = next((i for i, x in enumerate(distances) if x), None)
                count = 4 if first is None else first + 1
                expected = 0 if first is None else min(distances[first], 17)
                words = [(head + x) & U32 for x in distances[:count]]
                out = run(module, 'observe_cq', [{'reads': words}, head])
                self.assertEqual(out['result'], expected)
                self.assertEqual(out['events'], [['acquire', 'tail']] * count)

    def test_observer_contract_does_not_permit_an_inverted_test_or_an_inconsistent_ring(self):
        for old, new in [
            ('when count == 0', 'when count != 0'),
            ('limit ATTEMPTS', 'limit 3'),
            ('exhausted return 0;', 'exhausted return 17;'),
            ('else -> 17;', 'else -> 16;'),
            ('is ReadyCount -> n.value;', 'is ReadyCount -> 1;'),
            ('distance(acquire(tail), head)', 'distance(head, acquire(tail))'),
            ('= tail -% head;', '= head -% tail;'),
        ]:
            self.assertEqual(OBSERVE.count(old), 1)
            with self.subTest(control=new), self.assertRaises(AidError) as err:
                compile_source(OBSERVE.replace(old, new))
            self.assertEqual(err.exception.code, 'E72')

    def test_terminal_when_fallback_preserves_control_and_effects(self):
        m = compile_source(CHOICE)
        self.assertEqual(m.ir, compile_source(GUARDED).ir)
        for mode, value, reads in [
            (0, 42, ['s']),
            (1, 17, ['s', 'a']),
            (2, 18, ['s', 'b']),
            (U32, 18, ['s', 'b']),
        ]:
            out = run(m, 'choose', [mode, 17, 18])
            self.assertEqual((out['result'], out['events']), (value, [['acquire', s] for s in reads]))
        with self.assertRaises(AidError) as err:
            compile_source(CHOICE.replace('return x;', 'return k;'))
        self.assertEqual(err.exception.code, 'E13')
