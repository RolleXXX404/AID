"""Partial application keeps the source check, effects and a distinct ABI."""
from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from abi import describe
from check import compile_source
from model import run
from specialize import _verify, binding, specialize
from syntax import AidError, Parser, body_open, lex

ROOT = Path(__file__).resolve().parents[1]
ACCESS = (ROOT / 'examples/rings/access.aid').read_text(encoding='utf-8')
NOTIFY = (ROOT / 'examples/notify.aid').read_text(encoding='utf-8')
RECEIPT = (ROOT / 'examples/completion.aid').read_text(encoding='utf-8')
SIMPLE = 'proc f(x:u32,n:u32)->u32 uses[]{return x +% n;}'
TEMPLATE = (
    'proc f(a:loan view<u32,2>, x:u32)->u32 uses[read(a)]'
    ' ensures [all i in 0..2 { a[i]==x => result==x }] {return x;}'
)


class SpecializationTests(unittest.TestCase):
    def test_header_templates_are_not_executable_source(self):
        proc, = Parser(TEMPLATE).module()
        self.assertEqual(proc.families, {1: ('i', 0), 2: ('i', 1)})
        tokens = list(lex(TEMPLATE))
        start = body_open(tokens, 0)
        self.assertEqual([t.s for t in tokens[start:start+5]], ['{', 'return', 'x', ';', '}'])
        # A portable check must work with no libz3 installed. The full
        # end-to-end specialization of this template lives in test_families.
        with patch('solver_bridge.C.CDLL', side_effect=OSError('no solver')):
            with self.assertRaises(AidError) as failed:
                specialize(TEMPLATE, 'x', 9, proc='f')
        self.assertEqual(failed.exception.code, 'E74')

    def test_bindings_and_limits(self):
        for text, value in (('n=8', 8), ('n=0xff_ff', 65535), ('n=0', 0)):
            self.assertEqual(binding(text), ('n', value))
        for text in ('n=1;return', 'n=-1', 'n=7//note', 'n=0x', 'n=0x1__1', 'n=', '=1', 'n=x'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                binding(text)
        for value in (True, '8', -1, 1 << 32, 0.1):
            with self.assertRaises(ValueError):
                specialize(SIMPLE, 'n', value)
        with self.assertRaises(ValueError):
            specialize(NOTIFY, 'q', 1)
        with self.assertRaises(ValueError):
            specialize(RECEIPT, 'c', 1)
        with self.assertRaises(ValueError):
            specialize(ACCESS, 'head', 1)
        with self.assertRaises(ValueError):
            specialize(SIMPLE, 'k', 0)
        with self.assertRaises(ValueError):
            specialize(SIMPLE, 'x', 0, proc='absent')

    def test_every_capacity_and_arithmetic_edge(self):
        generic = compile_source(ACCESS)
        for n in (1, 2, 4, 8, 16, 32, 64, 128, 256):
            fixed = compile_source(specialize(ACCESS, 'n', n))
            for proc in generic.procs:
                symbol = f'{proc}__n_{n}'
                self.assertEqual(len(fixed.procs[symbol].params), 2)
                for ticket in (0, 1, n-1, n, 2*n, 0xffff_fffe, 0xffff_ffff):
                    for distance in (0, 1, n-1, n, n+1, 2*n, 2*n+1, 0xffff_ffff):
                        index = (ticket + (distance if proc.startswith('cq') else -distance)) & 0xffff_ffff
                        result = run(fixed, symbol, [index, ticket])
                        self.assertEqual(result, run(generic, proc, [index, ticket, n]))
                        if proc.startswith('sq'):
                            expected = 64 + (ticket % n)*64 if distance < n else 0
                        else:
                            expected = (0 if not distance else 1 if distance > 2*n else
                                        64 + n*64 + (ticket % (2*n))*32)
                        self.assertEqual(result['result'], expected)
                        self.assertEqual(len(result['events']), 1)

    def test_name_and_effects_are_preserved(self):
        source = '// proc }\r\n' + SIMPLE.replace('return', '// proc }\n return')
        module = compile_source(specialize(source, 'x', 0xffff_ffff))
        self.assertEqual(run(module, 'f__x_4294967295', [2])['result'], 1)
        selected = specialize(ACCESS, 'n', 8, proc='cq_read_offset')
        spec, = describe(compile_source(selected))['procedures']
        self.assertEqual(spec['symbol'], 'cq_read_offset__n_8')
        self.assertEqual([x['name'] for x in spec['parameters']], ['tail', 'ticket'])
        self.assertEqual(spec['effects'], [dict(effect='acquire', parameter='tail', ordering='acquire')])
        wire = 'wire Word:u32{v:0..32;}\n' + SIMPLE.replace('x +% n', 'Word.v(x) +% n')
        m = compile_source(specialize(wire, 'n', 8, target='wasm32'), 'wasm32')
        self.assertEqual(run(m, 'f__n_8', [10])['result'], 18)

    def test_cannot_mask_an_invalid_source_or_collide(self):
        with self.assertRaises(AidError) as err:
            specialize(SIMPLE.replace('+%', '+'), 'n', 0)
        self.assertEqual(err.exception.code, 'E16')
        with self.assertRaises(AidError):
            specialize(SIMPLE + 'proc g(q:slot<u32,1>)->u32 uses[]{return 0;}', 'n', 1, proc='f')
        with self.assertRaisesRegex(ValueError, 'already exists'):
            specialize(SIMPLE + SIMPLE.replace('f(', 'f__n_8('), 'n', 8, proc='f')

    def test_linear_arguments_stay_live(self):
        for source, name, key, value, args in (
            (NOTIFY, 'post_notify', 'mode', 1, [dict(tail=7, next=8, row=[9]*8), 3, 4, 5]),
            (RECEIPT, 'accept_cqe', 'v1', 42, [dict(head=7, next=8, row=[3,0,9,42]), 3, 0, 9]),
        ):
            ref = run(compile_source(source), name, args+[value])
            m = compile_source(specialize(source, key, value))
            self.assertEqual(run(m, f'{name}__{key}_{value}', args), ref)
            self.assertEqual(m.ir.count('store atomic'), 1)

    def test_reject_edited_body_or_binding(self):
        before = compile_source(SIMPLE).procs['f']
        proc = compile_source(specialize(SIMPLE, 'n', 8)).procs['f__n_8']
        with self.assertRaisesRegex(ValueError, 'binding'):
            _verify(before, proc, 'n', 9)
        copy = replace(proc, body=(*proc.body[:-1], replace(proc.body[-1], op='retain')))
        with self.assertRaisesRegex(ValueError, 'changed'):
            _verify(before, copy, 'n', 8)

    def test_cli_writes_new_source_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'eight.aid'
            cmd = [sys.executable, '-B', ROOT / 'aidc.py', 'specialize',
                   ROOT / 'examples/rings/access.aid', '--bind', 'n=8', '-o', path]
            subprocess.run(cmd, check=True, timeout=30)
            self.assertEqual(path.read_text(encoding='utf-8'), specialize(ACCESS, 'n', 8))
            path.write_bytes(b'keep')
            self.assertNotEqual(subprocess.run(cmd, capture_output=True, timeout=30).returncode, 0)
            self.assertEqual(path.read_bytes(), b'keep')
