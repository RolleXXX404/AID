"""Object dependencies after optimization, including section-local import parsing."""

import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from bundle import generate, link_notes
from check import compile_source
from incremental import ObjectSession, batch
from objectinfo import inspect_wasm

ROOT = Path(__file__).resolve().parents[1]
HEADER = b'\0asm\1\0\0\0'
ENTRY = b'\x03env\x01x'
ZERO = (
    'proc zero(d:edit view<u64,64>)->u32 uses[read(d),write(d)]{for i in 12..63 {store d[i]=0;}return 0;}'
)
TABLE = 'proc choose(x:u32)->u32 uses[]{return when(x){1->7;2->14;3->3;4->19;5->67;6->0;7->15;8->1;9->999;else->11;};}'


def section(payload):
    return b'\x02' + bytes([len(payload)]) + payload


class LinkageTests(unittest.TestCase):
    def test_function_table_memory_and_global(self):
        blob = section(
            b'\x04'
            + ENTRY
            + b'\0\x81\0'
            + ENTRY
            + b'\x01\x70\x01\x01\x05'
            + ENTRY
            + b'\x02\x03\x02\x04'
            + ENTRY
            + b'\x03\x7f\x01'
        )
        info = inspect_wasm(HEADER + blob)
        self.assertEqual(
            info['imports'],
            [
                dict(module='env', name='x', kind='function', type_index=1),
                dict(module='env', name='x', kind='table', minimum=1, maximum=5),
                dict(module='env', name='x', kind='memory', minimum_pages=2, maximum_pages=4, shared=True),
                dict(module='env', name='x', kind='global', mutable=True),
            ],
        )
        self.assertEqual(inspect_wasm(HEADER)['imports'], [])

    def test_import_never_reads_past_its_section(self):
        for suffix in [
            b'\0\x81',
            b'\x04',
            b'\x01\x02',
            b'\x02\x01\x03\x01',
            b'\x02\x02\0',
            b'\x02\x80\0\0',
            b'\x02\0\x81\x80\x04',
            b'\x03\x7f\x02',
            b'\x03\x7f',
            b'\x03\x20\x01',
        ]:
            with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                inspect_wasm(HEADER + section(b'\x01' + ENTRY + suffix) + b'\0\x01\0')
        empty = section(b'\0')
        for bad in (
            empty + empty,
            section(b'\0\0'),
            section(b'\x01\x06abc'),
            section(b'\x01\x01\xff\0\0\0'),
        ):
            with self.assertRaises(ValueError):
                inspect_wasm(HEADER + bad)

    def test_elf_and_wasm_optimized_imports(self):
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            module = compile_source(ZERO, target)
            for level in range(4):
                _, report = generate(module, ZERO.encode(), level, False)
                notes = list(link_notes(report))
                if target == 'wasm32':
                    self.assertIsNone(report['undefined_symbols'])
                    names = [x['name'] for x in report['object']['imports']]
                    self.assertEqual(names, ['__linear_memory'] + (['memset'] if level else []))
                else:
                    self.assertEqual(report['undefined_symbols'], ['memset'] if level else [])
                self.assertEqual(len(notes), int(level != 0))
                if notes:
                    self.assertIn(f'{target} O{level}', notes[0])
                    self.assertIn('memset', notes[0])

    def test_closed_rechecks_a_cached_object_and_batch_can_continue(self):
        session = ObjectSession()
        self.assertFalse(session.compile(ZERO, 'x86_64', 3).reused)
        with self.assertRaisesRegex(ValueError, 'x86_64 O3.*memset'):
            session.compile(ZERO, 'x86_64', 3, closed=True)
        self.assertTrue(session.compile(ZERO, 'x86_64', 3).reused)
        lines = [json.dumps(s).encode() for s in (ZERO, 'proc f()->u32 uses[]{return 1;}')]
        out = io.StringIO()
        self.assertEqual(batch(lines, out, 'aarch64', 2, True), 1)
        rejected, accepted = map(json.loads, out.getvalue().splitlines())
        self.assertNotIn('object_base64', rejected)
        self.assertRegex(rejected['error']['message'], 'aarch64 O2.*memset')
        self.assertTrue(accepted['ok'])

    def test_cli_target_and_dependencies_before_linking(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'src.aid'

            def invoke(text, target, level, command, dest, *flags):
                src.write_text(text, encoding='ascii')
                return subprocess.run(
                    [
                        sys.executable,
                        '-B',
                        ROOT / 'aidc.py',
                        command,
                        src,
                        '--target',
                        target,
                        '-O',
                        str(level),
                        '-o',
                        dest,
                        *flags,
                    ],
                    capture_output=True,
                    timeout=60,
                    text=True,
                )

            for command in ('obj', 'build'):
                dst = folder / command
                failure = invoke(ZERO, 'x86_64', 3, command, dst, '--closed')
                self.assertNotEqual(failure.returncode, 0)
                self.assertFalse(dst.exists())
                self.assertRegex(failure.stderr, 'x86_64 O3.*memset')
            for n, (text, target, level, pattern) in enumerate(
                (
                    (TABLE, 'wasm32', 0, None),
                    (TABLE, 'wasm32', 3, r'wasm32 O3.*DataCount .*id=12.*Data .*id=11'),
                    (ZERO, 'wasm32', 3, r'wasm32 O3.*function "env.memset"'),
                    (ZERO, 'x86_64', 3, r'x86_64 O3.*memset'),
                )
            ):
                dst = folder / str(n)
                success = invoke(text, target, level, 'build', dst)
                self.assertEqual(success.returncode, 0, success.stderr)
                self.assertEqual(success.stdout, f'OK: {dst / "report.json"}\n')
                if pattern:
                    self.assertRegex(success.stderr, pattern)
                else:
                    self.assertEqual(success.stderr, '')
