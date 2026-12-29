"""Controls for the separate EL0 notification schedules and thread race."""

from hashlib import sha256
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from verification.research.protocol_guest import CASES, PROBE, check_cases, check_race
from verification.research.protocol_totals import ADAPTER, PROBES, verify


class GuestTests(unittest.TestCase):
    def test_pinned_adapter_and_probe(self):
        self.assertEqual(PROBES[sha256(PROBE.read_bytes()).hexdigest()], 'one-shot')
        self.assertEqual(sha256((ROOT / 'verification/core/one_shot.rs').read_bytes()).hexdigest(), ADAPTER)
        self.assertEqual(len(CASES), 11)

    def test_published_runs(self):
        for suffix, expected in [
            ('matrix', (372, 0, 0, 0)),
            ('mixed', (180, 6, 87, 99)),
            ('one-shot', (175, 11, 56, 130)),
        ]:
            log = ROOT / f'verification/logs/2026-12-29-notification-{suffix}.txt'
            text = log.read_text(encoding='utf-8')
            totals = verify(text)
            counts = (totals['sq'], totals['cq'], totals['protocol_rings'])
            if suffix == 'one-shot':
                self.assertEqual(counts, (31656, 31656, 72))
                self.assertEqual(totals['policy'], 'one-shot')
            else:
                self.assertEqual(counts, (31566, 31566, 42))
            race = totals['race']
            self.assertEqual(race['controls'], {'cancel': 6, 'signal': 6})
            self.assertEqual(
                tuple(
                    race[start][outcome]
                    for start in ('immediate', 'announced')
                    for outcome in ('cancel', 'signal')
                ),
                expected,
            )
            for old, new in [
                ('ready=3', 'ready=4'),
                ('trials=64', 'trials=63'),
                ('new_signal=0', 'new_signal=1'),
                ('mask=', 'mask=10'),
                ('rings=0', 'rings=7'),
                ('root_used=0', 'root_used=1'),
                ('user_leaked=0', 'user_leaked=3'),
                ('PASS P3 A0', 'PASS P3 A2'),
                ('init SHA-256 ', 'init SHA-256 0'),
                ('EL0 probe SHA-256 ', 'EL0 probe SHA-256 0'),
                ('init passed=', 'init passed=0'),
                ('exit 0', 'exit 1'),
            ]:
                self.assertIn(old, text)
                with self.subTest(suffix=suffix, old=old), self.assertRaises(ValueError):
                    verify(text.replace(old, new, 1))

    def test_isolation_evidence_is_required_in_every_boot(self):
        log = ROOT / 'verification/logs/2026-12-29-notification-one-shot.txt'
        text = log.read_text(encoding='utf-8')
        for old, new in [
            (ADAPTER, '0' * 64),
            ('late_pending=0', 'late_pending=1'),
            ('shared-notify old_signal=1 pending=0', 'shared-notify old_signal=1 pending=1'),
            ('burst old_signal=3', 'burst old_signal=1'),
            ('silent old_signal=0', 'silent old_signal=1'),
            ('early-cancel early=0 cancel=1', 'early-cancel early=0 cancel=0'),
            ('accepted_new=1', 'accepted_new=0'),
            ('SQ=97 CQ=97', 'SQ=97 CQ=96'),
        ]:
            # Corrupt only the final occurrence, including the UEFI run.
            prefix, found, suffix = text.rpartition(old)
            self.assertTrue(found)
            with self.subTest(field=old), self.assertRaises(ValueError):
                verify(prefix + new + suffix)

    def test_guest_event_controls(self):
        valid = ['@aid:user name=init text="AID live SQ/CQ n=256 sq=518"']
        valid.extend(f'@aid:user name=init text="AID P3 {item} sq=3 cq=3 overflow=0"' for item in CASES)
        valid.append('@aid:init exit=0')
        self.assertEqual(check_cases(valid), valid[1:-1])
        for bad in (
            valid[1:],
            valid[:-1],
            valid[::-1],
            valid[:2] + valid[1:],
            [s.replace('new_signal=0', 'new_signal=1') for s in valid],
            [s.replace('old_signal=3', 'old_signal=1') for s in valid],
            [s.replace('pending=0', 'pending=1') for s in valid],
            [s.replace('accepted_new=1', 'accepted_new=0') for s in valid],
            [s.replace('overflow=0', 'overflow=1') for s in valid],
        ):
            with self.assertRaises(ValueError):
                check_cases(bad)

    def test_race_mask_and_rounds(self):
        valid = ['@aid:user name=init text="AID live SQ/CQ n=256 sq=518"']
        valid.extend(f'@aid:user name=init text="AID P3 {item} sq=3 cq=3 overflow=0"' for item in CASES)
        valid.append('@aid:init exit=0')
        race = (
            '@aid:user name=init text="AID race threads=2 peer_cpu=1 trials=64 controls=2 '
            'announced=31 late_pending=0 cancelled=2 mask=10 sq=64 cq=64 overflow=0"'
        )
        data = valid[:-1] + [race, valid[-1]]
        self.assertEqual(check_race(data, 4), race)
        for bad in (
            valid,
            data + [race],
            [race] + valid,
            [s.replace('mask=10', 'mask=9') for s in data],
            [s.replace('mask=10', 'mask=18446744073709551618') for s in data],
            [s.replace('peer_cpu=1', 'peer_cpu=4') for s in data],
            [s.replace('cancelled=2 mask', 'cancelled=1 mask') for s in data],
            [s.replace('trials=64', 'trials=63') for s in data],
            [s.replace('announced=31', 'announced=30') for s in data],
            [s.replace('late_pending=0', 'late_pending=1') for s in data],
        ):
            with self.assertRaises(ValueError):
                check_race(bad, 4)


if __name__ == '__main__':
    unittest.main()
