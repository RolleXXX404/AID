"""Controls for the separate EL0 notification schedules and thread race."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from verification.research.protocol_guest import CASES, check_cases, check_race


class GuestTests(unittest.TestCase):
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
            'announced=31 cancelled=2 mask=10 sq=64 cq=64 overflow=0"'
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
        ):
            with self.assertRaises(ValueError):
                check_race(bad, 4)


if __name__ == '__main__':
    unittest.main()
