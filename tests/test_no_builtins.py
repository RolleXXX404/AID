"""Backend attribute, cache separation, SIMD replay and final object audit."""

import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from aidllvm import emit, emit_bundle
from audit import closed
from bundle import generate
from check import compile_source
from incremental import ObjectSession, batch
from objectinfo import inspect_wasm
from test_linkage import ZERO, ROOT


class NoBuiltinsTests(TestCase):
    def test_exact_input_proofs_and_logical_interface(self):
        source = (ROOT / 'verification/lab/ClearWords.aid').read_text('ascii')
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            module = compile_source(source, target)
            regular, _ = generate(module, source.encode(), 3, False)
            changed, report = generate(module, source.encode(), 3, target != 'wasm32', no_builtins=True)
            for name in ('source.aid', 'proof-clear_words.smt2', 'raw.ll', 'flow.txt', 'abi.json'):
                self.assertEqual(changed[name], regular[name], name)
            self.assertIn(b'memset', regular['target.ll'])
            self.assertNotIn(b'memset', changed['target.ll'])
            self.assertTrue(report['no_builtins'])

    def test_fill_without_library_calls_on_all_targets(self):
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            module = compile_source(ZERO, target)
            raw = module.ir
            for opt in range(4):
                files, report = generate(module, ZERO.encode(), opt, target != 'wasm32', no_builtins=True)
                self.assertEqual(files['raw.ll'], raw.encode())
                self.assertTrue(report['no_builtins'])
                self.assertIn(b'"no-builtins"', files['target.ll'])
                self.assertNotIn(b'memset', files['target.ll'])
                self.assertEqual(files['module.o'], emit(raw, target, 'obj', opt, no_builtins=True))
                if target == 'wasm32':
                    self.assertEqual(
                        [x['name'] for x in inspect_wasm(files['module.o'])['imports']], ['__linear_memory']
                    )
                else:
                    closed(files['module.o'])
            legacy, _ = generate(module, ZERO.encode(), 3, False)
            self.assertIn(b'memset', legacy['target.ll'])
            self.assertNotIn(b'"no-builtins"', legacy['target.ll'])
            self.assertEqual(module.ir, raw)

    def test_no_cache_reuse_across_flags_or_allowing_a_missing_dependency(self):
        cache = ObjectSession()
        normal = cache.compile(ZERO)
        local = cache.compile(ZERO, no_builtins=True, closed=True)
        self.assertNotEqual(local.data, normal.data)
        self.assertFalse(local.reused)
        self.assertTrue(cache.compile(ZERO, no_builtins=True, closed=True).reused)
        with self.assertRaisesRegex(ValueError, 'memset'):
            cache.compile(ZERO, closed=True)
        with self.assertRaises(ValueError):
            cache.compile(ZERO, no_builtins=1)
        with patch('audit.imports', return_value='U external'):
            with self.assertRaisesRegex(ValueError, 'external'):
                cache.compile(ZERO, no_builtins=True, closed=True)
        module = compile_source(ZERO)
        with patch('bundle.imports', return_value='U external'):
            with self.assertRaisesRegex(ValueError, 'external'):
                generate(module, ZERO.encode(), 2, True, no_builtins=True)
        with self.assertRaisesRegex(ValueError, 'no-builtins'):
            generate(module, ZERO.encode(), 2, True, reviewed=True, no_builtins=True)
        with self.assertRaises(ValueError):
            emit_bundle(module.ir, 'aarch64', no_builtins='true')

    def test_batch_and_protected_protocol(self):
        lines = [json.dumps(ZERO).encode()] * 2
        output = io.StringIO()
        self.assertEqual(batch(lines, output, 'x86_64', 3, True, no_builtins=True), 0)
        rows = [json.loads(line) for line in output.getvalue().splitlines()]
        self.assertEqual([x['reused'] for x in rows], [False, True])
        self.assertTrue(all(x['no_builtins'] for x in rows))
        original = (ROOT / 'examples/ring.aid').read_text(encoding='ascii')
        raw = compile_source(original).ir
        self.assertIn('"no-builtins"', raw)
        before = emit_bundle(raw, 'aarch64', 3)
        after = emit_bundle(raw, 'aarch64', 3, no_builtins=True)
        self.assertEqual(before['obj'], after['obj'])

    def test_cli_build_many_and_simd_remark_replay(self):
        with TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'fill.aid'
            src.write_text(ZERO, encoding='ascii')

            def command(action, *opts):
                return subprocess.run(
                    [sys.executable, '-B', ROOT / 'aidc.py', action, src, '--no-builtins', *opts],
                    capture_output=True,
                    timeout=120,
                )

            out = folder / 'targets'
            args = [
                '--target',
                'aarch64',
                '--also-target',
                'wasm32',
                '--simd',
                '--loops',
                'auto',
                '--explain-simd',
                '-O3',
                '-o',
                out,
            ]
            p = command('build', *args)
            self.assertEqual(p.returncode, 0, p.stderr)
            for path in (out, out / 'aarch64', out / 'wasm32'):
                report = json.loads((path / 'report.json').read_text())
                self.assertTrue(report['no_builtins'])
            for target in ('aarch64', 'wasm32'):
                path = out / target
                for action, name in [('ir', 'target.ll'), ('asm', 'module.s')]:
                    result = command(action, '--target', target, '--simd', '--loops', 'auto', '-O3')
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, (path / name).read_bytes())
            closed_path = folder / 'closed.o'
            p = command('obj', '--closed', '-O3', '-o', closed_path)
            self.assertEqual(p.returncode, 0, p.stderr)
            closed(closed_path.read_bytes())
            for action, opts in [
                ('raw', []),
                ('check', []),
                ('build', ['--reviewed', '-o', folder / 'review']),
            ]:
                err = command(action, *opts)
                self.assertEqual(err.returncode, 2)
                self.assertIn(b'no-builtins', err.stderr)
