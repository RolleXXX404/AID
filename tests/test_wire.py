"""Portable wire layout conformance. No LLVM library or Git checkout required."""
from pathlib import Path
import unittest

from check import compile_source
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
MSG = (ROOT / 'examples/wire/msg_info.aid').read_text(encoding='utf-8')
PAIR = 'wire Pair: u32 { a: 0..8; _: 8..24; b: 24..32; } '
PROC = 'proc get(x: u32) -> u32 uses [] { return '
MAX = (1 << 64) - 1


class WireTests(unittest.TestCase):
    def assert_rejected(self, text, code):
        with self.assertRaises(AidError) as err:
            compile_source(text)
        self.assertEqual(err.exception.code, code)

    def test_exact_concept_example(self):
        book = (ROOT / 'AID-Language-0.1.md').read_text(encoding='utf-8')
        layout = MSG[MSG.index('wire MsgInfo'):].split('}', 1)[0] + '}'
        self.assertIn(layout, book)
        module = compile_source(MSG)
        self.assertEqual(module.wires['MsgInfo'].width, 64)
        self.assertEqual(module.ir.split('\n\n', 1)[0] + '\n',
                         (ROOT / 'verification/ipc.ll').read_text(encoding='utf-8'))

    def test_reference_roundtrip(self):
        module = compile_source(MSG)
        for nr, label in ((0, 0), (0xffff, 0xffffffff), (0x1234, 0x80ff002a)):
            for words in range(9):
                for caps in range(6):
                    for extra in (0, 1, 2, 255, 256, 257):
                        args = [nr, label, words, caps, extra]
                        enc = run(module, 'ipc_encode', args)['result']
                        if words + caps > 7 or caps > 4 or extra > 256:
                            self.assertEqual(enc, MAX, args)
                        else:
                            ext = ((extra - 1) << 23) | (1 << 31) if extra else 0
                            self.assertEqual(enc, nr | (words << 16) | (caps << 20) |
                                             ext | (label << 32), args)
                            self.assertEqual(run(module, 'ipc_extra', [enc])['result'], extra)

    def test_out_of_range_parameters(self):
        module = compile_source(MSG)
        for i, bad in enumerate((1 << 16, 1 << 32, 8, 5, 257)):
            for x in (bad, MAX):
                args = [0] * 5
                args[i] = x
                self.assertEqual(run(module, 'ipc_encode', args)['result'], MAX)

    def test_source_order_and_reserved_bits(self):
        s = PAIR + '''proc relay(x:signal<u32>, y:signal<u32>) -> u32
            uses [acquire(x), acquire(y)] {
                return Pair.pack(b=Pair.a(acquire(y)), a=Pair.b(acquire(x)));
            }'''
        result = run(compile_source(s), 'relay', [0xf9123456, 0xdeadbeef])
        self.assertEqual(result['events'], [['acquire', 'y'], ['acquire', 'x']])
        self.assertEqual(result['result'], 0xef0000f9)

    def test_full_width_and_repeated_reserved(self):
        for width in (32, 64):
            s = (f'wire W: u{width} {{ x: 0..{width}; }} '
                 f'proc f(n: u{width}) -> u{width} uses [] {{ return W.pack(x=W.x(n)); }}')
            value = (1 << width) - 1
            self.assertEqual(run(compile_source(s), 'f', [value])['result'], value)
        zeros = 'wire Zero: u32 { _: 16..32; _: 0..16; } ' + PROC + 'Zero.pack(); }'
        self.assertEqual(run(compile_source(zeros), 'get', [42])['result'], 0)

    def test_checked_field_bounds(self):
        s = PAIR + '''proc f(x: u32) -> u32 uses [] {
            guard x < 256 else { return 0; }
            return Pair.pack(b=x, a=1);
        }'''
        mod = compile_source(s)
        self.assertEqual(run(mod, 'f', [255])['result'], 0xff000001)
        self.assertEqual(run(mod, 'f', [256])['result'], 0)
        self.assert_rejected(s.replace('x < 256', 'x <= 256'), 'E46')

    def test_reserved_zeroes_refine_bound(self):
        s = '''wire Index: u64 { i: 0..3; _: 3..64; }
            proc load(a: view<u64,8>, i:u64) -> u64 uses [read(a)] {
                return a[Index.pack(i=bits(i,0,3))];
            }'''
        self.assertEqual(run(compile_source(s), 'load', [list(range(8)), MAX])['result'], 7)

    def test_contextual_wire(self):
        s = 'proc wire(wire:u32) -> u32 uses [] { return wire; }'
        self.assertEqual(run(compile_source(s), 'wire', [7])['result'], 7)

    def test_invalid_layouts(self):
        for fields, code in [
            ('a:0..0;', 'E40'), ('a:32..31;', 'E40'), ('a:0..33;', 'E40'),
            ('a:0..16; b:15..32;', 'E41'), ('_:0..32; a:0..1;', 'E41'),
            ('a:0..12; b:13..32;', 'E42'), ('', 'E42'),
            ('a:0..1; a:1..32;', 'E43'), ('pack:0..32;', 'E43'),
        ]:
            with self.subTest(fields=fields):
                self.assert_rejected('wire W: u32 {' + fields + '}' + PROC + '0;}', code)
        self.assert_rejected(PAIR + PAIR + PROC + '0;}', 'E11')
        self.assert_rejected(PAIR + PROC.replace('get', 'Pair') + '0;}', 'E11')

    def test_invalid_access_and_pack(self):
        for expr, code in [
            ('Other.a(x)', 'E44'), ('Pair.nope(x)', 'E44'), ('Pair._(x)', 'E44'),
            ('Pair.pack(a=0, b=1, _=1)', 'E44'), ('Pair.pack(c=0)', 'E44'),
            ('Pair.pack(a=0, a=1, b=2)', 'E45'), ('Pair.pack(b=0)', 'E45'),
            ('Pair.pack(a=256, b=0)', 'E46'), ('Pair.pack(a=0, b=x)', 'E46'),
            ('Pair.pack(a=x==0,b=0)', 'E12'), ('Pair.a(x==0)', 'E12'),
            ('Pair.pack(a=0,b=0,)', 'E03'),
        ]:
            with self.subTest(expr=expr):
                self.assert_rejected(PAIR + PROC + expr + ';}', code)
        self.assert_rejected(PAIR + PROC.replace('x: u32', 'x: u64') + 'Pair.a(x);}', 'E12')
        self.assert_rejected(PAIR + PROC.replace('-> u32', '-> u64') + 'Pair.pack(a=0,b=0);}', 'E12')
