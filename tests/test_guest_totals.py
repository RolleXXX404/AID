"""Recount guest evidence for each reviewed archive, independently of the compiler."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from verification import guest_totals as totals
from verification.core_revisions import NOTIFICATION_REVISION as OTHER, REVISION

ROOT = Path(__file__).resolve().parents[1]
FULL = ROOT / 'verification/logs/2027-01-01-b878f0d-full.md'
SECOND = ROOT / 'verification/logs/2027-01-01-b878f0d-core-23f58dc.txt'


class GuestTotalsTests(unittest.TestCase):
    def test_explicit_revision_and_pinned_counts(self):
        baseline = totals.verify(FULL.read_text())
        second = totals.verify(SECOND.read_text(), revision=OTHER[:7])
        for result in (baseline, second):
            self.assertEqual((result['boots'], result['rings']), (6, 54))
            self.assertEqual((result['sq'], result['cq']), (31074, 31074))
            self.assertEqual((result['cancel'], result['retain'], result['reverse']), (108, 222, 12))
            self.assertEqual(result['ready'], 18)
        self.assertEqual((baseline['exhausted'], second['exhausted']), (22, 24))
        with self.assertRaises(ValueError):
            totals.verify(SECOND.read_text())
        with self.assertRaises(ValueError):
            totals.verify(FULL.read_text(), revision=OTHER[:7])
        with self.assertRaises(ValueError):
            totals.verify(FULL.read_text(), revision='HEAD')

    def test_exact_archive_stamp_and_process_completion(self):
        raw = SECOND.read_text()
        marker = f'aid-core {OTHER} (Git archive)'
        for before, after in (
            (marker, marker + '\n' + marker),
            (marker, f'aid-core {REVISION} (Git archive)\n# {OTHER}'),
            (totals.NOTIFICATION_STAMP, totals.STAMP),
            (totals.NOTIFICATION_STAMP, totals.NOTIFICATION_STAMP + '1'),
            ('init passed=612', 'init passed=604'),
            ('exit 0', 'exit 1'),
            ('exit 0', ''),
        ):
            updated = raw.replace(before, after, 1)
            self.assertNotEqual(updated, raw)
            with self.subTest(change=before), self.assertRaises(ValueError):
                totals.verify(updated, revision=OTHER[:7])

    def test_counts_summary_cleanup_and_words_are_checked(self):
        report = FULL.read_text()
        boot = '| direct | A0 | 4K | 1 | 262144 | 604 |'
        for before, after in (
            (f'- AID Core `{REVISION}`.', f'- AID Core `{OTHER}`.'),
            (boot, boot + '\n' + boot),
            (boot, boot.replace('604', '605')),
            ('n=1 sq=8 cq=8', 'n=1 sq=8 cq=7'),
            ('n=1 sq=8 cq=8', 'n=1 sq=8 sq=8'),
            ('n=1 sq=8 cq=8', 'n=1 sq=8 typo=8'),
            ('n=1 sq=8 cq=8', 'n=1 sq=+8 cq=8'),
            ('rings=0 sleeps=0 polls=0', 'rings=0 sleeps=0 polls=1'),
            ('root_used=0 objs=0 user_leaked=0', 'root_used=0 objs=0 user_leaked=1'),
            ('PASS: complete experiment', 'STOP: incomplete run'),
        ):
            altered = report.replace(before, after, 1)
            self.assertNotEqual(altered, report)
            with self.subTest(change=before), self.assertRaises(ValueError):
                totals.verify(altered)

    def test_cli_outside_checkout_and_historical_rollover(self):
        legacy = FULL.with_name('2026-12-28-fixed-rollover.txt')
        self.assertTrue(totals.verify(legacy.read_text())['seeded'])
        with TemporaryDirectory() as work:
            cmd = [sys.executable, '-I', '-B', ROOT / 'verification/guest_totals.py']
            success = subprocess.run(
                [*cmd, '--revision', OTHER[:7], SECOND], cwd=work, capture_output=True, timeout=30
            )
            self.assertEqual(success.returncode, 0, success.stderr)
            self.assertIn(b"'cq': 31074", success.stdout)
            mismatch = subprocess.run([*cmd, SECOND], cwd=work, capture_output=True, timeout=30)
            self.assertEqual(mismatch.returncode, 2)
            self.assertNotIn(b'Traceback', mismatch.stderr)
            self.assertFalse(mismatch.stdout)
