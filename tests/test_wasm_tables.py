"""Checked table-free Wasm exports preserve every caller-owned address."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from abi import describe
from aidllvm import emit_bundle
from bundle import build, generate, link_notes
from check import compile_source
from test_linkage import TABLE
from test_wasm_host import TWO, wasm
from wasm_host import lookup_tables, select, validate


class LookupTables(unittest.TestCase):
    def test_selective_export_preserves_the_plain_object_and_raw_ir(self):
        module = compile_source(TABLE, 'wasm32')
        before, plain = generate(module, TABLE.encode(), 3, False)
        self.assertIn(12, [s['id'] for s in plain['object']['sections']])
        for level in range(4):
            with patch('bundle.emit_bundle', wraps=emit_bundle) as emitter:
                checked, files, report = wasm(TABLE, ['choose'], level, no_builtins=True)
            self.assertEqual(emitter.call_count, 2 if level else 1)
            self.assertEqual(checked.ir, module.ir)
            self.assertEqual(files['raw.ll'], module.ir.encode())
            self.assertEqual(files['module.o'], files['module.wasm'])
            self.assertNotIn(12, [s['id'] for s in report['object']['sections']])
            self.assertNotIn(11, [s['id'] for s in report['object']['sections']])
            self.assertEqual(report['wasm']['memory']['reserved_bytes'], 0)
            self.assertEqual(report['wasm'].get('avoided_lookup_tables', 0), int(level > 0))
            self.assertEqual(b'no-jump-tables' in files['target.ll'], level > 0)
            if level:
                self.assertIn('zero bytes reserved', ' '.join(link_notes(report)))
                a, b = emitter.call_args_list
                self.assertEqual(a.args, b.args)
                self.assertEqual({**a.kwargs, 'wasm_no_tables': True}, b.kwargs)
        after, _ = generate(module, TABLE.encode(), 3, False)
        self.assertEqual(before, after)

    def test_export_without_table_is_unchanged(self):
        for level in range(4):
            with patch('bundle.emit_bundle', wraps=emit_bundle) as emitter:
                module, files, report = wasm(TWO, ['pick'], level)
            self.assertEqual(emitter.call_count, 1)
            self.assertNotIn('avoided_lookup_tables', report['wasm'])
            ordinary = emit_bundle(module.ir, 'wasm32', level, wasm_exports=select(module, ['pick']))
            self.assertEqual(ordinary['obj'], files['module.wasm'])
            self.assertEqual(ordinary['asm'], files['module.s'])
            self.assertEqual(ordinary['ir'], files['target.ll'])
        with self.assertRaises(ValueError):
            emit_bundle(module.ir, 'wasm32', 3, wasm_no_tables=True)
        with self.assertRaises(ValueError):
            emit_bundle(module.ir, 'wasm32', 3, wasm_no_tables=1, wasm_exports=(('pick', 'pick'),))

    def test_second_candidate_is_fully_checked_and_never_accepted_with_data(self):
        module = compile_source(TABLE, 'wasm32')
        exports = select(module, ['choose'])
        candidate = emit_bundle(module.ir, 'wasm32', 3, wasm_exports=exports)
        self.assertEqual(lookup_tables(candidate), 1)
        self.assertEqual(lookup_tables(dict(candidate, ir=b'')), 0)
        self.assertEqual(lookup_tables(dict(candidate, obj=candidate['obj'] + b'\x0b\x01\x00')), 0)
        with self.assertRaisesRegex(ValueError, 'zero bytes'):
            validate(candidate['obj'], exports, describe(module))
        for kind in (11, 12):
            with self.assertRaisesRegex(ValueError, f'section {kind}'):
                validate(b'\0asm\1\0\0\0' + bytes([kind, 1, 0]), exports, describe(module))
        with TemporaryDirectory() as work:
            folder = Path(work) / 'module'
            with patch('bundle.emit_bundle', return_value=candidate) as emit:
                with self.assertRaisesRegex(ValueError, 'section 12'):
                    build(module, TABLE.encode(), folder, 3, False, wasm_export=['choose'])
                self.assertEqual(emit.call_count, 2)
            self.assertFalse(folder.exists())

    def test_nested_function_and_separate_simd_replay(self):
        helper = TABLE.replace(
            'proc choose(x:u32)->u32 uses[]{return ', 'fn pick(x:u32)->u32='
        ).removesuffix('}')
        text = helper + 'proc choose(x:u32)->u32 uses[]{return pick(x);}'
        _, files, r = wasm(text, ['choose'], 3, simd='simd128', explain_simd=True, no_builtins=True)
        self.assertEqual(r['wasm']['avoided_lookup_tables'], 1)
        self.assertEqual(r['simd']['remarks']['matched'], ['target.ll', 'module.s', 'module.o'])
        self.assertIn(b'"no-builtins"', files['target.ll'])
        self.assertEqual(r['wasm']['memory']['reserved_bytes'], 0)
