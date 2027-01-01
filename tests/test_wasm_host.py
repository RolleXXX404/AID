"""Opt-in Wasm bundles, independent of the raw IR and the ELF review path."""

from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from abi import describe
from aidllvm import emit_bundle
from bundle import build, generate
from check import compile_source
from wasm_host import select, validate

TWO = """proc pick(x:u32)->u32 uses[]{return x;}
proc next_word(x:u32)->u32 uses[]{return x+%1;}"""
NESTED = """module stats {
  fn next_word(x:u32)->u32=x+%1;
  pub proc count(x:u32)->u32 uses[]{return next_word(x);}
  pub proc wrap(x:i64)->i64 uses[]{return x;}
}"""


def wasm(text, names, level=3, **kwargs):
    m = compile_source(text, 'wasm32')
    files, report = generate(m, text.encode(), level, False, wasm_export=names, **kwargs)
    return m, files, report


class HostTests(unittest.TestCase):
    def test_flag_is_an_i32_on_the_wire_and_a_union_in_typescript(self):
        source = 'proc toggle(x:boolean)->bool uses[]{return !x;}'
        _, files, report = wasm(source, ['toggle'])
        (export,) = report['wasm']['exports']
        self.assertEqual(export['parameters'], ['i32'])
        self.assertEqual(export['result'], 'i32')
        (proc,) = json.loads(files['abi.json'])['procedures']
        self.assertEqual(proc['arguments'][0]['type'], 'bool')
        self.assertEqual(proc['result']['type'], 'bool')
        self.assertIn(b'"toggle": (p0: 0 | 1) => 0 | 1;', files['module.d.mts'])
        self.assertIn(b'zeroext i1 @toggle(i1 zeroext ', files['raw.ll'])

    def test_selected_symbols_and_signature(self):
        m, files, report = wasm(NESTED, ['stats::wrap'])
        self.assertEqual(files['raw.ll'], m.ir.encode())
        self.assertNotIn(b'wasm-export-name', files['raw.ll'])
        self.assertEqual(files['target.ll'].count(b'"wasm-export-name"'), 1)
        self.assertEqual(files['module.o'], files['module.wasm'])
        host = report['wasm']
        self.assertEqual(host['memory']['name'], '__linear_memory')
        self.assertFalse(host['memory']['shared'])
        self.assertEqual(host['memory']['reserved_bytes'], 0)
        self.assertEqual(host['resolved_calls'], 0)
        (item,) = host['exports']
        self.assertEqual(item['name'], 'stats::wrap')
        self.assertEqual(item['symbol'], m.resolve('stats::wrap'))
        self.assertEqual(item['parameters'], ['i64'])
        self.assertEqual(item['result'], 'i64')
        self.assertIn(b'"stats::wrap": (p0: bigint) => bigint;', files['module.d.mts'])
        self.assertNotIn(b'stats::count', files['module.mjs'])
        self.assertIn('wasm_host.py', report['compiler_sha256'])
        for key in ('module.wasm', 'module.mjs', 'module.d.mts'):
            self.assertEqual(report['files'][key]['sha256'], sha256(files[key]).hexdigest())
        self.assertEqual(report['files']['module.wasm']['sha256'], host['sha256'])
        default, plain = generate(m, NESTED.encode(), 3, False)
        self.assertNotIn('wasm', plain)
        self.assertNotIn('module.wasm', default)
        self.assertEqual(default['raw.ll'], files['raw.ll'])

    def test_exposure_requires_a_public_procedure(self):
        m = compile_source(NESTED, 'wasm32')
        for requested in (
            [],
            [''],
            ['count'],
            ['stats::next_word'],
            [m.resolve('stats::count')],
            ['stats::count', 'stats::count'],
            ['stats::wrap\0'],
            ['*'],
            [1],
            'stats::wrap',
        ):
            with self.subTest(requested=requested), self.assertRaises(ValueError):
                select(m, requested)
        with self.assertRaises(ValueError):
            wasm(TWO, ['missing'])
        with self.assertRaises(ValueError):
            generate(compile_source(TWO), TWO.encode(), 3, False, wasm_export=['pick'])
        raw = m.ir
        for request in (
            (('missing', 'other'),),
            (('a', 'x'), ('b', 'x')),
            (('a', 'x'), ('a', 'y')),
            (('a\0', 'x'),),
            (('a',),),
        ):
            with self.assertRaises(ValueError):
                emit_bundle(raw, 'wasm32', wasm_exports=request)
        with self.assertRaises(ValueError):
            emit_bundle(raw, 'aarch64', wasm_exports=(('f', 'f'),))

    def test_reordered_selection_is_stable(self):
        _, a, r = wasm(TWO, ['next_word', 'pick'])
        _, b, s = wasm(TWO, ['pick', 'next_word'])
        self.assertEqual(a, b)
        self.assertEqual(r, s)

    def test_binary_identity_types_and_memory_are_checked_on_actual_bytes(self):
        m, files, _ = wasm(TWO, ['pick'])
        raw = files['module.wasm']
        selected = select(m, ['pick'])
        abi = describe(m)
        same_width = b'\x04pick\x00\x00'
        self.assertIn(same_width, raw)
        # Rebinding to a different function with the same signature is invalid.
        for damaged in (
            raw.replace(same_width, b'\x04pick\x00\x01', 1),
            raw.replace(same_width, b'\x04pick\x02\x00', 1),
            raw.replace(b'__linear_memory', b'__other__memory', 1),
            raw.replace(b'\x60\x01\x7f\x01\x7f', b'\x60\x01\x7e\x01\x7f', 1),
            raw + b'\x08\x01\x00',
            raw + b'\x0b\x01\x00',
            raw + b'\x00\x0c\x0breloc.OTHER',
            raw[:-1],
        ):
            self.assertNotEqual(damaged, raw)
            with self.assertRaises(ValueError):
                validate(damaged, selected, abi)
        with self.assertRaises(ValueError):
            validate(raw, select(m, ['next_word', 'pick']), abi)
        altered = json.loads(files['abi.json'])
        altered['procedures'][0]['result']['type'] = 'f32'
        with self.assertRaises(ValueError):
            validate(raw, selected, altered)

    def test_relocations_cannot_be_published_as_executable_code(self):
        module = compile_source(NESTED, 'wasm32')
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder) / 'pkg'
            with (
                patch('wasm_host.shutil.which', return_value=None),
                self.assertRaisesRegex(ValueError, 'wasm-ld'),
            ):
                build(module, NESTED.encode(), out, 0, False, wasm_export=['stats::count'])
            self.assertFalse(out.exists())
            with (
                patch('wasm_host._link', side_effect=lambda obj: (obj, 'bad link')),
                self.assertRaises(ValueError),
            ):
                build(module, NESTED.encode(), out, 0, False, wasm_export=['stats::count'])
            self.assertEqual(list(Path(folder).iterdir()), [])

    def test_simd_diagnostic_replay_keeps_exports(self):
        _, files, r = wasm(TWO, ['pick'], simd='simd128', explain_simd=True)
        self.assertEqual(r['simd']['remarks']['matched'], ['target.ll', 'module.s', 'module.o'])
        self.assertEqual(files['module.o'], files['module.wasm'])

    def test_only_direct_call_relocations_are_accepted_before_linking(self):
        source = NESTED.encode()
        module = compile_source(NESTED, 'wasm32')
        # Check the section ordinal, relocation kind, offset and body bounds.
        unlinked, _ = generate(module, source, 0, False)
        self.assertIn(b'reloc.CODE', unlinked['module.o'])
        from objectinfo import _WasmReader
        from wasm_host import _relocations

        code = b'\x10\x80\x80\x80\x80\x00\x0b'
        one = b'\x04\x01\x00\x01\x00'
        self.assertEqual(_relocations(_WasmReader(one), code, 4), 1)
        for bad in (b'\x03' + one[1:], one[:2] + b'\x07' + one[3:], one[:3] + b'\x02\x00', one + b'\x00'):
            with self.assertRaises(ValueError):
                _relocations(_WasmReader(bad), code, 4)
