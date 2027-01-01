"""Integrity, reproducibility and failure behavior of build bundles."""
from dataclasses import FrozenInstanceError, fields, is_dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import MappingProxyType
import unittest
from unittest.mock import patch

from aidllvm import disassemble, emit_bundle, version
from bundle import build, generate
from check import compile_source
from objectinfo import inspect_elf, inspect_wasm
from verification.frontend import example_source

ROOT = Path(__file__).resolve().parents[1]
IPC = (ROOT / 'examples/ipc.aid').read_text(encoding='utf-8')
RING = (ROOT / 'examples/ring.aid').read_text(encoding='utf-8')


class BuildTests(unittest.TestCase):
    def test_build_inputs_only_share_immutable_definitions(self):
        def walk(value, seen):
            if type(value) in (str, bytes, int, bool, type(None)) or id(value) in seen:
                return
            seen.add(id(value))
            if type(value) is tuple:
                for item in value:
                    walk(item, seen)
            elif type(value) is MappingProxyType:
                for key, item in value.items():
                    walk(key, seen)
                    walk(item, seen)
            else:
                self.assertTrue(is_dataclass(value) and type(value).__dataclass_params__.frozen, type(value))
                for f in fields(value):
                    walk(getattr(value, f.name), seen)

        for path in sorted((ROOT / 'examples').rglob('*.aid')):
            with self.subTest(path=path):
                source = example_source(path)
                module = compile_source(source)
                self.assertIsNotNone(module._input)
                walk(module._input, set())
                if any(p.loops or p.retries for p in module.procs.values()):
                    walk(compile_source(source,loops='keep')._input,set())

    def test_build_rejects_mixed_inputs_before_llvm(self):
        source = 'proc f(x:u32)->u32 uses[]{return x;}'
        other = source.replace('return x', 'return 8')
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as work:
                module = compile_source(source, target)
                path = Path(work) / 'mixed'
                with patch('bundle.emit_bundle') as llvm:
                    for data in (other.encode(), ('// new\n' + source).encode(), bytearray(source.encode())):
                        with self.assertRaisesRegex(ValueError, 'source'):
                            build(module, data, path, 2, False)
                    module.graphs['f'] = compile_source(other, target).graphs['f']
                    with self.assertRaisesRegex(ValueError, 'graphs changed'):
                        build(module, source.encode(), path, 2, False)
                    llvm.assert_not_called()
                self.assertEqual(list(Path(work).iterdir()), [])

    def test_build_rejects_metadata_drift_and_detached_copies(self):
        source = (
            'module codec {pub const N:u32=1;pub proc f(x:u32)->u32 uses[] '
            'ensures [result==x]{return x;}}'
        )
        module = compile_source(source)
        name, = module.procs
        proc = module.procs[name]
        with self.assertRaises(FrozenInstanceError):
            proc.ensures = ()
        with self.assertRaises(TypeError):
            proc.aliases['new'] = 'x'
        with self.assertRaises(TypeError):
            module.package.symbols[name] = None
        with self.assertRaises(TypeError):
            proc.body[0] = None
        with patch('bundle.emit_bundle') as llvm:
            with self.assertRaisesRegex(ValueError, 'complete checked module'):
                generate(replace(module), source.encode(), 2, True)
            for key, value in (
                ('procs', {name: replace(proc, ensures=())}),
                ('target', 'riscv64'),
                ('constants', {}),
                ('package', None),
            ):
                with self.subTest(key=key), patch.object(module, key, value):
                    with self.assertRaisesRegex(ValueError, 'changed after checking'):
                        generate(module, source.encode(), 2, True)
            llvm.assert_not_called()

    def test_abi_flow_and_proofs_keep_the_same_input_during_emission(self):
        source = 'proc f(x:u32)->u32 uses[] ensures [result==x]{return x;}'
        module = compile_source(source)
        expected = generate(module, source.encode(), 2, True)

        def mutate_working_copy(ir, target, level):
            # The backend gets the verified IR. Edits to the caller's tables
            # cannot change what the rest of this build describes.
            module.graphs.clear()
            module.procs.clear()
            module.target = 'wasm32'
            return emit_bundle(ir, target, level)

        with patch('bundle.emit_bundle', side_effect=mutate_working_copy):
            self.assertEqual(generate(module, source.encode(), 2, True), expected)
        with self.assertRaisesRegex(ValueError, 'changed after checking'):
            generate(module, source.encode(), 2, True)

    def test_normalized_line_endings_preserve_original_utf8(self):
        source = '// проверка\n' + IPC
        reference = compile_source(source)
        for end in ('\n', '\r\n', '\r'):
            text = source.replace('\n', end)
            self.assertEqual(compile_source(text).ir, reference.ir)
            files, report = generate(reference, text.encode(), 2, True)
            self.assertEqual(files['source.aid'], text.encode())
            self.assertEqual(report['files']['source.aid']['sha256'], sha256(text.encode()).hexdigest())
            self.assertEqual(files['raw.ll'], reference.ir.encode())

    def test_native_reports_match_checked_ir_and_actual_object(self):
        for target in ('aarch64', 'riscv64', 'x86_64'):
            with self.subTest(target=target):
                files, info = generate(compile_source(IPC, target), IPC.encode(), 2, True)
                self.assertEqual(info, json.loads(files['report.json']))
                self.assertEqual(info['undefined_symbols'], [])
                self.assertEqual(info['tools']['llvm'], version())
                self.assertEqual(files['raw.ll'], (ROOT / 'verification/ipc.ll').read_bytes())
                self.assertIn(b'target triple = ', files['target.ll'])
                self.assertIn(b'ipc_extra', files['module.h'])
                self.assertIn(b'ipc_extra', files['module.rs'])
                self.assertIn(b'ipc_extra', files['disassembly.txt'])
                func, = info['object']['functions']
                self.assertEqual(func['name'], 'ipc_extra')
                self.assertEqual(func['reference'], f'verification/asm/ipc.{target}.s')
                self.assertEqual(func['stack_frame_bytes'], 0)
                for name, metadata in info['files'].items():
                    self.assertEqual(len(files[name]), metadata['bytes'])
                    self.assertEqual(sha256(files[name]).hexdigest(), metadata['sha256'])
                for line in files['SHA256SUMS'].decode().splitlines():
                    digest, name = line.split('  ')
                    self.assertEqual(sha256(files[name]).hexdigest(), digest)

    def test_unknown_is_not_zero_stack(self):
        src = IPC.replace('caps <= 4', 'caps < 4')
        files, report = generate(compile_source(src), src.encode(), 2, True)
        symbol, = report['object']['functions']
        self.assertIsNone(symbol['reference'])
        self.assertIsNone(symbol['stack_frame_bytes'])
        with self.assertRaisesRegex(ValueError, 'riscv64'):
            inspect_elf(files['module.o'], 'riscv64', {})

    def test_wasm_is_relocatable_and_not_a_native_audit(self):
        module = compile_source(IPC, 'wasm32')
        files, report = generate(module, IPC.encode(), 0, False)
        self.assertIsNone(report['undefined_symbols'])
        self.assertIsNone(report['object']['functions'])
        self.assertTrue(any(s.get('name') == 'linking' for s in report['object']['sections']))
        for name in ('module.h', 'module.rs', 'disassembly.txt'):
            self.assertNotIn(name, files)
        with self.assertRaisesRegex(ValueError, 'ELF'):
            generate(module, IPC.encode(), 2, True)

    def test_bad_sections_and_bad_instructions(self):
        for data in (b'', b'\0asm\1\0\0\0\x01\x80', b'\0asm\1\0\0\0\x00\x02\x03a'):
            with self.assertRaises(ValueError):
                inspect_wasm(data)
        with self.assertRaisesRegex(ValueError, 'truncated'):
            inspect_elf(b'\x7fELF', 'aarch64', {})
        with self.assertRaisesRegex(RuntimeError, 'undecodable'):
            disassemble(b'\x01', 'aarch64')

    def test_output_is_reproducible_in_other_directories(self):
        with tempfile.TemporaryDirectory() as work:
            a = Path(work) / 'one'
            b = Path(work) / 'two with spaces'
            for path in (a, b):
                build(compile_source(RING), RING.encode(), path, 2, True)
            self.assertEqual({p.name: p.read_bytes() for p in a.iterdir()},
                             {p.name: p.read_bytes() for p in b.iterdir()})
            before = (a / 'report.json').read_bytes()
            with self.assertRaisesRegex(ValueError, 'already exists'):
                build(compile_source(IPC), IPC.encode(), a, 2, True)
            self.assertEqual((a / 'report.json').read_bytes(), before)

    def test_failed_checks_leave_no_partial_output(self):
        with tempfile.TemporaryDirectory() as work, patch('bundle.imports', return_value='U memset'):
            dst = Path(work) / 'result'
            with self.assertRaisesRegex(ValueError, 'unresolved'):
                build(compile_source(IPC), IPC.encode(), dst, 2, True)
            self.assertFalse(dst.exists())
            report = build(compile_source(IPC), IPC.encode(), dst, 2, False)
            self.assertEqual(report['undefined_symbols'], ['memset'])

    def test_cli_preserves_input_bytes(self):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / 'вход.aid'
            src.write_bytes(IPC.replace('\n', '\r\n').encode())
            dst = Path(work) / 'output'
            subprocess.run([sys.executable, '-B', ROOT / 'aidc.py', 'build', src,
                            '--closed', '-o', dst], check=True, capture_output=True, timeout=30)
            self.assertEqual(src.read_bytes(), (dst / 'source.aid').read_bytes())
            self.assertEqual((dst / 'raw.ll').read_bytes(), (ROOT / 'verification/ipc.ll').read_bytes())
            self.assertNotIn(work, (dst / 'report.json').read_text())
            piped = Path(work) / 'from-pipe'
            subprocess.run([sys.executable, '-B', ROOT / 'aidc.py', 'build', '-',
                            '--closed', '-o', piped], input=src.read_bytes(), check=True,
                           capture_output=True, timeout=30)
            self.assertEqual({p.name:p.read_bytes() for p in dst.iterdir()},
                             {p.name:p.read_bytes() for p in piped.iterdir()})

    def test_c_name_conflict_does_not_discard_elf(self):
        src = 'proc switch()->u32 uses[]{return 0;}'
        files, report = generate(compile_source(src), src.encode(), 2, True)
        self.assertIn('switch', report['c_header_error'])
        self.assertNotIn('module.h', files)
        self.assertIn('module.rs', files)
        self.assertIn('module.o', files)
