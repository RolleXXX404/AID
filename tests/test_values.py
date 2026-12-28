"""One-word abstractions and edge-local type evidence."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe, interface
from check import compile_source
from flowcheck import InvalidGraph
from model import run
from syntax import AidError

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples/systems'
VALUES = (EXAMPLES / 'values.aid').read_text(encoding='ascii')
PORT = 'value class Port(val number:u32) in 1..=65535; '
INDEX = 'value class Index(u32) in 0..4; '
SIMPLE = PORT + 'proc f(x:u32)->Port uses[]{guard x is Port else return Port(1);return x;}'
BAD = INDEX + 'proc f(x:u32)->u32 uses[]{if x is Index {let v=x.value;} return x.value;}'


def value_cases():
    yield SIMPLE, 'OK'
    yield SIMPLE.replace('return Port(1)', 'return Port(0)'), 'E91'
    yield SIMPLE.replace('return x;', 'return Port(x);'), 'E55'
    yield SIMPLE.replace('return x;', 'return 1;'), 'E55'
    yield SIMPLE.replace('Port(1)', 'Port(65536)'), 'E91'
    yield SIMPLE.replace('x is Port', 'x !is Port'), 'E55'
    yield SIMPLE.replace('x:u32', 'x:u64'), 'E12'
    yield SIMPLE.replace('x is Port', 'x is Unknown'), 'E93'
    yield SIMPLE.replace('1..=65535', '1..1'), 'E91'
    yield SIMPLE.replace('1..=65535', '0..0'), 'E91'
    yield SIMPLE.replace('1..=65535', '1..=0x100000000'), 'E91'
    yield SIMPLE.replace('return x;', 'return x +% 1;'), 'E55'
    yield BAD, 'E91'
    yield BAD.replace('return x.value;', 'return x;'), 'OK'
    yield PORT + 'proc f(x:Port)->u32 uses[]{return x.number;}', 'OK'
    yield PORT + 'proc f(x:Port)->u32 uses[]{return x.value;}', 'E91'
    yield PORT + 'proc f(x:Port)->u32 uses[]{return raw(x);}', 'E91'
    yield PORT + 'proc f(x:Port)->u32 uses[]{return code(x);}', 'E91'
    yield PORT + 'proc f(x:Port)->u32 uses[]{return x;}', 'E55'
    yield PORT + INDEX + 'proc f(x:Port)->Index uses[]{return x;}', 'E55'
    yield PORT + INDEX + 'proc f(x:Port)->Index uses[]{return Index(x.number);}', 'E91'
    yield (
        PORT
        + 'proc f(x:u32)->u32 uses[]{let mut y=x; guard y is Port else return 0; y=0; return y.number;}',
        'E91',
    )
    yield (
        PORT
        + 'proc f(x:u32)->u32 uses[]{let mut y=x; let p=y; guard p is Port else return 0; y=0; return p.number;}',
        'OK',
    )
    yield (
        PORT
        + 'proc f(s:signal<u32>)->u32 uses[acquire(s)]{guard acquire(s) is Port else return 0;return acquire(s).number;}',
        'E91',
    )
    yield (
        PORT
        + 'proc f(s:signal<u32>)->u32 uses[acquire(s)]{let p=acquire(s); guard p is Port else return 0;return p.number;}',
        'OK',
    )
    yield 'address P:u32; proc f(x:u32)->u32 uses[]{guard x is P else return 0;return 1;}', 'E93'
    yield 'address P:u32; proc f(x:u32)->P uses[]{return P(x);}', 'E91'
    yield (
        'enum Kind:u32{A=2;B=7;}proc f(x:u32)->Kind uses[]{if x is Kind {return x;} else return Kind.A;}',
        'E02',
    )
    yield (
        'enum Kind:u32{A=2;B=7;}proc f(x:u32)->Kind uses[]{guard x is Kind else return Kind.A;return x;}',
        'OK',
    )
    yield (
        INDEX
        + 'const FIRST:Index=Index(0);const RAW:u32=FIRST.value;proc first()->u32 uses[]{return RAW;}',
        'OK',
    )
    yield INDEX + 'const WRONG:Index=Index(4);proc f()->u32 uses[]{return 0;}', 'E91'
    yield INDEX + 'proc f(x:u32)->Index uses[]{guard x<4 else return Index(0); return Index(x);}', 'OK'
    yield INDEX + 'proc f(x:u32)->Index uses[]{return Index(x);}', 'E91'
    yield (
        INDEX
        + 'fn f(x:u32)->Index requires [x is Index] ensures [result.value==x] = x;proc g()->Index uses[]{return f(3);}',
        'OK',
    )
    yield INDEX + 'fn f(x:u32)->Index requires [x is Index] = x;proc g()->Index uses[]{return f(4);}', 'E76'
    yield INDEX + 'proc f(x:u32)->u32 uses[] ensures [Index(x).value==x]{return x;}', 'E72'
    yield INDEX + 'proc f(x:u32)->u32 uses[] ensures [x is Index => Index(x).value==x]{return x;}', 'OK'
    yield VALUES.replace('n == 3 => result == data[3]', 'n == 3 => result == data[2]'), 'E72'
    yield VALUES.replace('0..4', '0..5'), 'E24'


class ValueClassTests(unittest.TestCase):
    def test_controls(self):
        for i, (src, status) in enumerate(value_cases()):
            with self.subTest(case=i):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_boundary_and_abi(self):
        m = compile_source(SIMPLE)
        for n in (0, 1, 2, 65534, 65535, 65536, 2**32 - 1):
            out = run(m, 'f', [n])
            self.assertEqual(out['value_class'], 'Port')
            self.assertEqual(out['result'], n if 1 <= n <= 65535 else 1)
        self.assertIn('define i32 @f(i32 %p0)', m.ir)
        self.assertNotIn('alloca', m.ir)
        self.assertIn('Aid_valid_Port', interface(m, 'c'))
        self.assertIn('#[repr(transparent)]', interface(m, 'rust'))
        (domain,) = describe(m)['domains']
        self.assertEqual((domain['minimum'], domain['maximum'], domain['member']), ('1', '65535', 'number'))

    def test_input_validation(self):
        module = compile_source(PORT + 'proc f(x:Port)->u32 uses[]{return x.number;}')
        for n in (0, 65536, 2**32):
            with self.assertRaises(ValueError):
                run(module, 'f', [n])
        row = compile_source(
            PORT + 'struct Packet{dst:Port;}proc f(p:Packet)->u32 uses[read(p)]{return p.dst.number;}'
        )
        self.assertEqual(run(row, 'f', [{'dst': 42}])['result'], 42)
        with self.assertRaises(ValueError):
            run(row, 'f', [{'dst': 0}])

    def test_smart_cast_and_refusal(self):
        m = compile_source(VALUES)
        for n in (0, 1, 2, 3, 4, 7, 9, 10, 2**32 - 1):
            self.assertEqual(run(m, 'lane_index', [n])['result'], min(n, 4))
            self.assertEqual(run(m, 'known_channel', [n])['result'], n if n in (7, 9) else 0)
            out = run(m, 'pick', [[11, 22, 33, 44], n])
            self.assertEqual(out['result'], 11 * (n + 1) if n < 4 else 0)
            self.assertEqual(len(out['events']), int(n < 4))

    def test_wrong_test_edge_cannot_license_a_cast(self):
        m = compile_source(SIMPLE)
        graph = m.graphs['f']
        entry = graph.blocks[0]
        (op,) = entry.instructions
        bad = replace(op, op='!is')
        m.graphs['f'] = replace(graph, blocks=(replace(entry, instructions=(bad,)), *graph.blocks[1:]))
        with self.assertRaises(InvalidGraph):
            _ = m.ir
