"""Cache only complete, identical in-process proofs and keep builders fail-closed."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from bundle import generate
from check import compile_source, compile_with_proofs
from proof_profile import Session
from syntax import AidError
import solver_bridge

ROOT = Path(__file__).resolve().parents[1]
FAMILY = (ROOT / 'verification/families/copy.aid').read_text('ascii')
SINGLE = 'proc f(x:u32)->u32 uses[] ensures [result==x] {return x;}'
ENTRY = 'fn small(x:u32)->u32 requires [x<4] ensures [result==x] = x;'
CALL = ENTRY + 'proc p(n:u32)->u32 uses[] ensures [result<=3] {guard n<4 else return 0;return small(n);}'


class ProfileTests(unittest.TestCase):
    def test_exact_program_only_and_no_cross_session_hits(self):
        real = solver_bridge.solve
        with patch.object(solver_bridge, 'solve', wraps=real) as called:
            with Session() as cache:
                compile_source(SINGLE)
                compile_source('// moved\n' + SINGLE, target='x86_64')
                self.assertEqual(called.call_count, 1)
                self.assertEqual([x['reused'] for x in cache.records], [False, True])
                with self.assertRaisesRegex(AidError, 'E72'):
                    compile_source(SINGLE.replace('==', '!='))
                with self.assertRaisesRegex(AidError, 'E72'):
                    compile_source(SINGLE.replace('return x', 'return 0'))
                self.assertEqual(called.call_count, 3)
                with patch('solver_bridge.version', return_value='different'):
                    compile_source(SINGLE)
                self.assertEqual(called.call_count, 4)
            with cache:
                compile_source(SINGLE)
            compile_source(SINGLE)
            self.assertEqual(called.call_count, 6)

    def test_requirements_and_unknown_are_never_reused_as_proofs(self):
        with Session() as cache:
            compile_source(ENTRY)
            with self.assertRaisesRegex(AidError, 'E75'):
                compile_source(ENTRY.replace('x<4', 'x<0'))
            with patch('solver_bridge.solve', side_effect=solver_bridge.Unknown(0, 'deadline')):
                for _ in range(2):
                    with self.assertRaisesRegex(AidError, 'E74'):
                        compile_source(SINGLE)
            with patch('solver_bridge.solve', return_value=None), self.assertRaisesRegex(AidError, 'E74'):
                compile_source(SINGLE)
            compile_source(SINGLE)
            self.assertEqual([item['reused'] for item in cache.records], [False, False])
        with Session(capacity=0) as cache:
            compile_source(SINGLE)
            compile_source(SINGLE)
            self.assertFalse(any(row['reused'] for row in cache.records))

    def test_proof_timings_cover_entry_and_call_and_families(self):
        with Session(reuse=False) as session:
            m, p = compile_with_proofs(CALL)
        report = session.report(m, p)
        rows = [c for item in report['passes'] for c in item['checks']]
        self.assertEqual([c['phase'] for c in rows], ['entry', 'ensures', 'call', 'ensures'])
        self.assertEqual(rows[2]['callee'], 'small')
        self.assertEqual([c['status'] for c in rows], ['sat', 'unsat', 'unsat', 'unsat'])
        with Session() as session:
            m, p = compile_with_proofs(FAMILY)
        checks = session.report(m, p)['passes'][0]['checks']
        self.assertEqual(len(checks), 65)
        self.assertEqual(checks[62]['family'], dict(binder='i', index=62))
        self.assertTrue(all(c['ns'] >= 0 and c['bytes'] > 0 for c in checks))

    def test_identical_rendering_is_required_on_all_targets(self):
        src = SINGLE
        with Session() as session:
            for t in ('aarch64', 'x86_64', 'riscv64', 'wasm32'):
                cached, _ = generate(compile_source(src, t), src.encode(), 2, False)
                with Session(reuse=False):
                    uncached, _ = generate(compile_source(src, t), src.encode(), 2, False)
                self.assertEqual(cached, uncached)
        self.assertEqual(sum(r['reused'] for r in session.records), 7)

    def test_cli_build_group_and_atomic_refusal(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'f.aid'
            src.write_text(SINGLE)

            def cli(*args):
                return subprocess.run(
                    [sys.executable, '-B', ROOT / 'aidc.py', *args], capture_output=True, timeout=60
                )

            run = cli('prove', src, '--profile')
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(json.loads(run.stdout)['queries'], 1)
            out = folder / 'out'
            positive = cli('build', src, '--target', 'aarch64', '--also-target', 'wasm32', '-o', out)
            self.assertEqual(positive.returncode, 0, positive.stderr)
            self.assertEqual(json.loads((out / 'report.json').read_text())['profile']['reused'], 3)
            subprocess.run(['sha256sum', '-c', '--quiet', 'SHA256SUMS'], cwd=out, check=True)
            for args in (['--also-target', 'aarch64'], ['--also-target', 'wasm32', '--closed']):
                self.assertNotEqual(cli('build', src, *args, '-o', folder / 'missing').returncode, 0)
                self.assertFalse((folder / 'missing').exists())
            src.write_text('proc f(s:signal<u32>)->u32 uses[acquire(s)]{return acquire(s);}')
            result = cli('build', src, '--also-target', 'wasm32', '-o', folder / 'failure')
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'E07', result.stderr)
            self.assertFalse((folder / 'failure').exists())
            self.assertFalse(any(folder.glob('.aid-targets-*')))
