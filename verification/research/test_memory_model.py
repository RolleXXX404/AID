"""Local controls for AArch64 litmus input, model output and executable checks."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from verification.research.litmus_native import histogram, linked_trial, native_input
from verification.research.memory_model import CASES, FILES, artifacts, observation, validate
from verification.research.snapshot_host import parse

PUBLISH = r"""Test AIDPublish Allowed
States 3
1:X8=0; 1:X9=0;
1:X8=0; 1:X9=42;
1:X8=1; 1:X9=42;
No
Witnesses
Positive: 0 Negative: 3
Condition exists (1:X8=1 /\ 1:X9=0)
Observation AIDPublish Never 0 3
Time AIDPublish 0.01
Hash=0123456789abcdef0123456789abcdef"""

NATIVE = """Test AIDPublish Allowed
Histogram (2 states)
900000:>1:X8=0; 1:X9=0;
100000:>1:X8=1; 1:X9=42;
No

Witnesses
Positive: 0, Negative: 1000000
Condition exists (1:X8=1 /\\ 1:X9=0) is NOT validated
Hash=0123456789abcdef0123456789abcdef
Observation AIDPublish Never 0 1000000
Time AIDPublish 1.0"""

ASM = """#START _litmus_P1
    ldar w7,[x1]
    ldr x8,[x2]
#START _litmus_P0
    str x9,[x1]
    stlr w0,[x2]
"""

DUMP = """0000000000000500 <P0>:
    500: f9000029 str x9, [x1]
    504: 889ffc40 stlr w0, [x2]

0000000000000620 <P1>:
    620: 88dffc27 ldar w7, [x1]
    624: f9400048 ldr x8, [x2]
"""


class MemoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code = artifacts(False)
        cls.source = (FILES / 'AIDPublish.litmus').read_text(encoding='ascii')
        cls.predicate = cls.source.splitlines()[-1]

    def test_exact_inputs(self):
        for case in CASES:
            source = (FILES / f'AID{case}.litmus').read_text(encoding='ascii')
            self.assertEqual(validate(source, case, self.code), source.splitlines()[-1])
            with self.assertRaises(ValueError):
                validate(source.replace('exists', 'forall'), case, self.code)
        for old, new in (
            ('LDAR', 'LDR'),
            ('STLR', 'STR'),
            ('row=0', 'row=1'),
            ('X3=42', 'X3=0'),
            ('X9=0', 'X9=42'),
        ):
            with self.assertRaises(ValueError):
                validate(self.source.replace(old, new), 'Publish', self.code)

    def test_native_elf_sample_accounting(self):
        rows = [f'{i} 1 0 {int(i < 5)}' for i in range(64)]
        raw = '\n'.join(rows)
        actual = parse(raw, 69)
        self.assertEqual((actual['early'], actual['fresh'], actual['stale']), (64, 5, 0))
        for bad in (
            '\n'.join(rows[1:]),
            raw.replace('0 1 0 1', '0 1 -1 2'),
            raw.replace('0 1 0 1', '0 0 0 1'),
        ):
            with self.assertRaises(ValueError):
                parse(bad, 69)

    def test_exact_snapshot_and_harness(self):
        source = (FILES / 'AIDSnapshotBA.litmus').read_text(encoding='ascii')
        harness = native_input('SnapshotBA', source)
        self.assertIn('CSEL W10,WZR,W8,EQ', harness)
        self.assertIn('1:X10=0)', harness)
        with self.assertRaises(ValueError):
            validate(harness, 'SnapshotBA', self.code)
        with self.assertRaises(ValueError):
            validate(source.replace('LDAR W8,[X1]', 'LDAR W8,[X0]'), 'SnapshotBA', self.code)

    def test_missing_or_changed_herd_results(self):
        good = observation(PUBLISH, 'Publish', self.predicate)
        self.assertEqual(good['matching'], [])
        for bad in (
            PUBLISH.replace('Never', 'Unknown'),
            PUBLISH.replace('States 3', 'States 2'),
            PUBLISH.partition('Time')[0],
            PUBLISH.replace('Positive: 0', 'Positive: 1'),
            PUBLISH.replace('1:X8=1; 1:X9=42;', '1:X8=1; 1:X9=0;'),
            PUBLISH.replace('1:X8=1; 1:X9=42;', '1:X8=0; 1:X9=42;'),
        ):
            with self.assertRaises(ValueError):
                observation(bad, 'Publish', self.predicate)

    def test_native_counts_require_modeled_states(self):
        model = observation(PUBLISH, 'Publish', self.predicate)
        self.assertEqual(histogram('Publish', NATIVE, 1_000_000, model)['matching'], 0)
        for old, new in (
            ('1:X8=1; 1:X9=42;', '1:X8=1; 1:X9=0;'),
            ('900000', '899999'),
            (':>', '*>'),
            ('Never', 'Sometimes'),
            ('abcdef', 'abedef'),
            ('Positive: 0', 'Positive: 1'),
        ):
            with self.assertRaises(ValueError):
                histogram('Publish', NATIVE.replace(old, new), 1_000_000, model)

    def test_linked_instruction_sequence(self):
        windows = linked_trial(self.source, ASM, DUMP)
        self.assertEqual(windows['P1']['bytes'], '27fcdf88480040f9')
        for bad in (
            DUMP.replace('504:', '50c:'),
            DUMP.replace('ldar', 'ldr'),
            DUMP.replace('w0', 'x0'),
            DUMP.replace('P0', 'other'),
        ):
            with self.assertRaises(ValueError):
                linked_trial(self.source, ASM, bad)
        for old, new in (('x2', 'x1'), ('stlr', 'str'), ('w0', 'x0')):
            with self.assertRaises(ValueError):
                linked_trial(self.source, ASM.replace(old, new), DUMP.replace(old, new))


if __name__ == '__main__':
    unittest.main()
