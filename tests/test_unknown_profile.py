"""A saved failure is never promoted, even when every isolated run concludes."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import aidc
from check import compile_source
from postcheck import group_claims
from syntax import AidError
from test_unknown import SIX, adapter, cases
from unknown_profile import context, measure, profile
import solver_bridge


def snapshot(text, *, index=0, group=8):
    with tempfile.TemporaryDirectory() as folder:
        trace = Path(folder) / 'unknown.smt2'
        entry = 'solver_bridge.solve_grouped' if group > 1 else 'solver_bridge.solve'
        with group_claims(group), patch(entry, side_effect=solver_bridge.Unknown(index, 'probe')):
            try:
                compile_source(text)
            except AidError as ex:
                if ex.code != 'E74':
                    raise
                aidc.dump_unknown([ex], trace)
            else:
                raise AssertionError('missing failure')
        return trace.read_bytes()


class ProfileTests(unittest.TestCase):
    def test_known_shapes(self):
        for case in cases():
            with self.subTest(phase=case.proof['phase']), tempfile.TemporaryDirectory() as temp:
                trace = Path(temp) / 'failed.smt2'
                text = case.library + '\n' + case.source if case.library else case.source
                with (
                    patch('solver_bridge.C.CDLL', return_value=adapter(case)),
                    self.assertRaises(AidError) as caught,
                ):
                    compile_source(text)
                aidc.dump_unknown([caught.exception], trace)
                where, _, command, _ = context(trace.read_bytes())
                self.assertEqual(where['phase'], case.proof['phase'])
                self.assertEqual(command, case.strategy)

    def test_replay_does_not_change_unknown(self):
        text = SIX.replace('result == x\n', 'result != x\n')
        raw = snapshot(text)
        summary = profile(raw, 2)
        self.assertEqual(summary['status'], 'unknown')
        self.assertEqual(summary['code'], 'E74')
        self.assertFalse(summary['authorizes_build'])
        self.assertEqual(summary['original_sha256'], sha256(raw).hexdigest())
        rows = summary['isolated']
        self.assertEqual(len(rows), 7)
        self.assertEqual(rows[0]['claims'], list(range(1, 7)))
        self.assertEqual(rows[0]['responses'], ['sat'] * 2)
        for i, row in enumerate(rows[1:], 1):
            self.assertEqual(row['claims'], [i])
            self.assertEqual(row['responses'], ['sat' if i == 6 else 'unsat'] * 2)
            self.assertGreater(row['bytes'], 0)
            self.assertEqual(row['p95_ns'], max(row['elapsed_ns']))
        all_true = profile(snapshot(SIX, index=3, group=1))
        self.assertEqual(all_true['isolated'][0]['responses'], ['unsat'])
        self.assertEqual(all_true['original']['claims'], [4])
        self.assertFalse(all_true['authorizes_build'])

    def test_cli_retains_failure_and_refuses_to_replace_a_report(self):
        raw = snapshot('proc f(x:double)->u32 uses[fp] ensures[result<=5,result==0]{return 0;}')
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'failure.smt2'
            path.write_bytes(raw)
            out = Path(temp) / 'diagnosis.json'
            cmd = [sys.executable, '-B', aidc.__file__, 'diagnose-unknown', path, '-o', out]
            r = subprocess.run(cmd, capture_output=True, timeout=25)
            self.assertEqual(r.returncode, 1, r.stderr)
            self.assertIn(b'E74', r.stderr)
            data = out.read_bytes()
            self.assertEqual(out.stat().st_mode & 0o077, 0)
            report = json.loads(data)
            self.assertEqual(report['original']['claims'], [1, 2])
            self.assertEqual(report['isolated'][0]['responses'], ['unsat'])
            self.assertIn('fpa2bv', report['command'])
            self.assertEqual(subprocess.run(cmd, capture_output=True, timeout=25).returncode, 2)
            self.assertEqual(out.read_bytes(), data)
            self.assertEqual(path.read_bytes(), raw)

    def test_rejects_noncanonical_transcripts_before_any_replay(self):
        raw = snapshot(SIX)
        for bad in (
            raw[1:],
            raw.replace(b'5000', b'9000'),
            raw + b'(check-sat)\n',
            raw.replace(b'claim0 claim1', b'claim0 claim2'),
            raw.replace(b'(check-sat)', b'(check-sat-using unsupported)'),
            raw.replace(b'(set-logic QF_BV)', b'(set-logic ALL)'),
            raw.replace(b'phase ensures_group', b'phase ensures'),
            raw.replace(b'(push 1)', b'(assert true) (check-sat)\n(push 1)'),
        ):
            with patch('subprocess.run') as child, self.assertRaises(ValueError):
                profile(bad)
            child.assert_not_called()

    def test_isolated_timeout_cannot_be_a_proof(self):
        with patch('subprocess.run', side_effect=subprocess.TimeoutExpired('z3', 12)):
            self.assertEqual(measure('test', 1)['responses'], ['process_timeout'])
        with patch('subprocess.run', return_value=subprocess.CompletedProcess('z3', 0, b'unknown\n', b'')):
            self.assertEqual(measure('test', 1)['responses'], ['unknown'])
