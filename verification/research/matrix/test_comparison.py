"""A valid law may still express the wrong mathematics."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import solver_bridge
from syntax import AidError

from . import comparison, compiler
from .agreement import Rejected, SPEC
from .comparison import compare
from .compiler import build, compile_matrix, publish
from .execute import execute
from .proof import Proof
from .test_matrix import CASES, read

HERE = Path(__file__).parent
REFERENCE = read('transform')
COLUMN = (HERE / 'references/column.aid').read_text('ascii')
WRONG = (HERE / 'references/wrong.aid').read_text('ascii')
DRIVER = [sys.executable, '-B', '-m', 'verification.research.matrix']


class ComparisonTests(unittest.TestCase):
    def test_examples_are_not_circular(self):
        data = json.loads((CASES / 'transform.json').read_text())
        good = compile_matrix(COLUMN, against=REFERENCE, opt=0)
        self.assertEqual(execute(good, data)['outputs']['y'], [20, 30, 10])
        self.assertFalse(good.summary()['reference']['identical_source'])
        bad = compile_matrix(WRONG, opt=0)
        self.assertEqual(execute(bad, data)['outputs']['y'], [1, 1, 1])
        with self.assertRaisesRegex(Rejected, 'M15') as failure:
            compare(WRONG, REFERENCE)
        models = failure.exception.detail['witnesses']
        self.assertEqual(set(models), {'python', 'rust'})
        for witness in models.values():
            self.assertTrue(witness['differences'])
            self.assertEqual(witness['candidate'], execute(bad, witness['input']))
            self.assertEqual(witness['reference'], execute(good, witness['input']))
            self.assertTrue(all(item['axes'] == ('Dst',) for item in witness['differences']))

    def test_signature_vs_arithmetic_errors(self):
        for other in (
            REFERENCE.replace('Dst', 'Out'),
            REFERENCE.replace('-> u32', '-> u64'),
            REFERENCE.replace('x: loan', 'v: loan')
            .replace('read(x)', 'read(v)')
            .replace('max(x)', 'max(v)')
            .replace('x[s]', 'v[s]'),
            REFERENCE.replace('Src=3', 'Src=2'),
            REFERENCE.replace('u32', 'u64'),
        ):
            with self.assertRaisesRegex(Rejected, 'M14'):
                compare(other, REFERENCE)
        with self.assertRaisesRegex(AidError, 'M04'):
            compare(REFERENCE.replace('w[s,d]', 'w[d,s]'), REFERENCE)
        with self.assertRaisesRegex(Rejected, 'M07') as err:
            compare(REFERENCE, REFERENCE.replace('255', '65535'))
        self.assertEqual(err.exception.detail['side'], 'reference')

    def test_success_only_and_same_failure_code_are_insufficient(self):
        source = read('elementwise')
        first, second = [line for line in source.splitlines() if 'guard' in line]
        swapped = source.replace(first + '\n' + second, second + '\n' + first)
        with self.assertRaisesRegex(Rejected, 'M15') as error:
            compare(swapped, source)
        for w in error.exception.detail['witnesses'].values():
            self.assertEqual([w[k]['result'] for k in ('candidate', 'reference')], [2, 1])
            self.assertEqual(w['candidate']['stores'], 0)
            self.assertEqual(w['reference']['stores'], 0)
            self.assertEqual(w['candidate']['outputs'], w['reference']['outputs'])
        tighter = REFERENCE.replace('max(x) <= 255', 'max(x) <= 254')
        with self.assertRaisesRegex(Rejected, 'M15') as error:
            compare(tighter, REFERENCE)
        for w in error.exception.detail['witnesses'].values():
            self.assertEqual(w['candidate']['stores'], 0)
            self.assertEqual(w['reference']['stores'], 3)
            self.assertEqual(w['candidate']['outputs']['y'], w['input']['y'])

    def test_order_of_equations_and_u64_models(self):
        src = read('extrema')
        rows = [s for s in src.splitlines() if ' = ' in s]
        self.assertEqual(len(rows), 3)
        different = src.replace('\n'.join(rows), '\n'.join(rows[::-1]))
        verified = compare(different, src)
        self.assertEqual(len(verified.python.clauses), 10)
        value = 'matrix a<L=1>(x:loan view<u64,L>,o:edit view<u64,L>)->u64 uses[read(x),write(o)]{Math{o[i:L]=x[i];}return 0;}'
        capped = value.replace('=x[i];', '=min(x[i],18446744073709551614);')
        with self.assertRaisesRegex(Rejected, 'M15') as error:
            compare(capped, value)
        for w in error.exception.detail['witnesses'].values():
            self.assertEqual(w['input']['x'], [2**64 - 1])

    def test_checked_bundles_have_both_queries_and_erase_the_reference(self):
        options = dict(target='aarch64', profile='neon', opt=2)
        _, plain = build(COLUMN, **options)
        checked, files = build(COLUMN, against=REFERENCE, **options)
        self.assertEqual(files['reference.matrix'], REFERENCE.encode())
        self.assertEqual(files['reference-law.txt'].decode(), checked.reference.spec.canonical())
        for key in ('module.o', 'module.s', 'raw.ll', 'target.ll', 'binding.rs'):
            self.assertEqual(files[key], plain[key])
        meta = json.loads(files['matrix.json'])
        for lang, n in [('python', 4), ('rust', 1)]:
            smt = files[f'comparison-{lang}.smt2']
            self.assertEqual(meta['reference'][lang]['claims'], n)
            self.assertEqual(meta['reference'][lang]['bytes'], len(smt))
            self.assertEqual(
                subprocess.check_output(['z3', '-in', '-smt2'], input=smt, timeout=60).split(),
                [b'unsat'] * n,
            )
        _, again = build(COLUMN, against=REFERENCE, **options)
        self.assertEqual(files, again)

    def test_inconclusive_reference_can_never_fall_back(self):
        for problem in [
            patch.object(solver_bridge, 'solve', side_effect=solver_bridge.Unknown(0, 'deadline')),
            patch.object(comparison, 'rust_comparison', side_effect=Rejected('M13', 'unknown')),
            patch.object(comparison, 'rust_comparison', return_value=(None, {})),
        ]:
            with problem, tempfile.TemporaryDirectory() as work, patch.object(compiler, 'attempt') as emit:
                dest = Path(work) / 'build'
                with self.assertRaisesRegex(Rejected, 'M1[03]'):
                    publish(COLUMN, dest, against=REFERENCE)
                emit.assert_not_called()
                self.assertFalse(dest.exists())
        with (
            patch.object(comparison, 'rust_comparison', return_value=(Proof('invalid', (), 0), None)),
            self.assertRaisesRegex(Rejected, 'M10'),
        ):
            compare(WRONG, REFERENCE)
        with (
            patch.object(comparison, 'rust_comparison', return_value=(None, {})),
            self.assertRaisesRegex(Rejected, 'M13'),
        ):
            compare(WRONG, REFERENCE)

    def test_cli_refusal_and_independent_exports(self):
        ref = CASES / 'transform.aid'
        sample = HERE / 'references/column.aid'
        for encoder in ('python', 'rust'):
            script = subprocess.check_output(
                [*DRIVER, 'compare', sample, '--against', ref, '--format', 'smt2', '--encoder', encoder],
                timeout=45,
            )
            self.assertIn(b'(set-logic QF_BV)', script)
            if encoder == 'rust':
                self.assertEqual(
                    script, subprocess.check_output([SPEC, '--compare', sample, ref], timeout=45)
                )
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder) / 'rejected'
            proc = subprocess.run(
                [
                    *DRIVER,
                    'build',
                    HERE / 'references/wrong.aid',
                    '--against',
                    ref,
                    '-o',
                    out,
                    '--diagnostic-format=json',
                ],
                capture_output=True,
                timeout=60,
            )
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(json.loads(proc.stderr)['code'], 'M15')
            self.assertFalse(out.exists())

    def test_native_unknown_and_invalid_reference_location(self):
        primary = HERE / 'references/column.aid'
        reference = CASES / 'transform.aid'
        with tempfile.TemporaryDirectory() as work:
            tool = Path(work) / 'z3'
            tool.write_text('#!/bin/sh\nwhile IFS= read -r line; do :; done\necho unknown\n')
            tool.chmod(0o700)
            result = subprocess.run(
                [SPEC, '--compare', primary, reference], env={'PATH': work}, capture_output=True, timeout=30
            )
            self.assertEqual((result.returncode, result.stdout), (2, b''))
            self.assertEqual(json.loads(result.stderr)['code'], 'M13')
            bad = Path(work) / 'rejected-reference.aid'
            bad.write_text(REFERENCE.replace('w[s,d]', 'w[d,s]'))
            result = subprocess.run([SPEC, '--compare', primary, bad], capture_output=True, timeout=30)
            self.assertEqual((result.returncode, result.stdout), (1, b''))
            error = json.loads(result.stderr)
            self.assertEqual((error['code'], error['file']), ('M04', str(bad)))
