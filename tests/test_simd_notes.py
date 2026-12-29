"""LLVM diagnostics must explain the actual build without becoming its evidence."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from aidllvm import SIMD_FEATURES
from bundle import build, generate
from check import compile_source
from simd_notes import parse_log

ROOT = Path(__file__).resolve().parents[1]
FOLD = """proc delta(a:loan view<u32,16>,c:u32)->u32 uses[read(a)]{
    let mut mask:u32=0;
    for i in 0..16 {mask|=a[i]^c;}
    return mask;
}"""
ID = 'proc id(x:u32)->u32 uses[] ensures [result==x]{return x;}'


class SimdNotes(unittest.TestCase):
    def test_attribution_never_guesses_an_unknown_symbol_or_unreported_cost(self):
        lines = [
            'remark: before pass',
            'Running pass: SLPVectorizerPass on a (21 instructions)',
            'Running analysis: DemandedBitsAnalysis on a',
            'remark: <unknown>:0:0: candidate with cost 16 and threshold 0',
            'remark: <unknown>:0:0: candidate with cost 16 and threshold 0',
            'Running pass: OtherPass on a',
            'remark: other',
            'Running pass: LoopVectorizePass on missing (10 instructions)',
            'remark: missing',
            'Running pass: LoopVectorizePass on aid.fn.b (1 instruction)',
            'remark: vectorized loop',
            'Skipping pass: other',
            'remark: ignored',
        ]
        rows = parse_log(lines, {'a', 'aid.fn.b'})
        self.assertEqual(rows['unattributed'], 4)
        self.assertEqual(rows['omitted'], 0)
        (a,) = rows['functions']['a']
        (b,) = rows['functions']['aid.fn.b']
        self.assertEqual(
            (a['llvm_pass'], a['count'], a['cost'], a['threshold']), ('SLPVectorizerPass', 2, 16, 0)
        )
        self.assertEqual(b, dict(llvm_pass='LoopVectorizePass', message='vectorized loop', count=1))

    def test_excess_messages_are_counted(self):
        lines = ['Running pass: SLPVectorizerPass on f']
        lines.extend(f'remark: cost {-i}' for i in range(35))
        lines.append('remark: ' + 'x' * 1025)
        rows = parse_log(lines, {'f'})
        self.assertEqual(rows['omitted'], 4)
        self.assertEqual(rows['functions']['f'][1]['cost'], -1)
        self.assertNotIn('threshold', rows['functions']['f'][1])

    def test_remarks_do_not_change_any_output_across_concurrent_profiles(self):
        def check(profile):
            target = SIMD_FEATURES[profile][0]
            m = compile_source(FOLD, target, loops='keep')

            def emit(notes):
                files, report = generate(
                    m, FOLD.encode(), 3, target != 'wasm32', simd=profile, explain_simd=notes
                )
                self.assertEqual('remarks' in report['simd'], notes)
                self.assertEqual('simd_notes.py' in report['compiler_sha256'], notes)
                for key in ('report.json', 'SHA256SUMS'):
                    del files[key]
                return files, report['simd']['functions']['delta']

            before, original = emit(False)
            after, traced = emit(True)
            remarks = traced.pop('remarks')
            self.assertEqual(traced, original)
            self.assertEqual(before, after)
            self.assertEqual(emit(False), (before, original))
            if profile == 'simd128':
                self.assertTrue(
                    any(
                        r['llvm_pass'] == 'LoopVectorizePass' and 'vectorized loop' in r['message']
                        for r in remarks
                    )
                )

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(check, SIMD_FEATURES))

    def test_diagnostic_failures_leave_no_directory(self):
        m = compile_source(ID)
        with tempfile.TemporaryDirectory() as work:
            dst = Path(work) / 'out'
            with patch(
                'simd_notes.subprocess.run', return_value=subprocess.CompletedProcess([], 0, b'{}')
            ) as bad:
                # The Wasm build has no external nm probe. Exercise the replay only.
                module = compile_source(ID, 'wasm32')
                with self.assertRaisesRegex(ValueError, 'changed compiler output'):
                    build(module, ID.encode(), dst, 2, False, simd='simd128', explain_simd=True)
                bad.assert_called_once()
            self.assertFalse(dst.exists())
            with self.assertRaisesRegex(ValueError, 'explain-simd requires'):
                build(m, ID.encode(), dst, 2, True, explain_simd=True)
            self.assertFalse(dst.exists())

    def test_even_a_positive_remark_never_passes_the_machine_gate(self):
        m = compile_source(ID)
        fake = {
            'functions': {'id': [dict(llvm_pass='LoopVectorizePass', message='vectorized loop', count=1)]}
        }
        with (
            patch('simd_notes.collect', return_value=fake),
            self.assertRaisesRegex(ValueError, 'no confirmed'),
        ):
            generate(m, ID.encode(), 3, True, simd='neon', require_simd=['id'], explain_simd=True)

    def test_cli_and_explicit_scalar_policy(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            src = root / 'case.aid'
            src.write_text(FOLD, encoding='ascii')

            def cli(action, *args):
                return subprocess.run(
                    [sys.executable, '-B', ROOT / 'aidc.py', action, src, '--explain-simd', *args],
                    capture_output=True,
                    timeout=45,
                )

            for args in (('raw', '--simd'), ('build',)):
                self.assertIn(b'--explain-simd requires', cli(*args).stderr)
            dst = root / 'out'
            options = ['--simd', 'simd128', '--target', 'wasm32', '-o', dst]
            bad = cli('build', *options, '-O0', '--require-simd', 'delta')
            self.assertIn(b'no confirmed', bad.stderr)
            self.assertFalse(dst.exists())
            good = cli('build', *options, '-O3', '--keep-scalar', 'delta')
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertIn(b'explicitly kept scalar', good.stderr)
            info = json.loads((dst / 'report.json').read_bytes())['simd']
            self.assertEqual(info['remarks']['matched'], ['target.ll', 'module.s', 'module.o'])
            self.assertEqual(info['functions']['delta']['status'], 'scalar')
