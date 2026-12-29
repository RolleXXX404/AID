"""Static destination displacements must retain exact induction provenance."""

from pathlib import Path
import unittest

from check import compile_source, compile_with_proofs
from loopir import POLICIES
from model import run
from syntax import AidError

SHIFTED = (Path(__file__).resolve().parents[1] / 'verification/loops/shift.aid').read_text('ascii')
FIXED = """const OFF:u32=4;
proc shifted(a:edit view<u32,64>, b:loan view<u32,60>) -> u32
    uses [read(a), write(a), read(b)]
    ensures [a[0]==old(a[0]), a[63]==b[59]] {
    for i in 0..60 { store a[i+OFF]=b[i]; }
    return 0;
}"""


def shifted_cases():
    yield FIXED, 'OK'
    yield SHIFTED, 'OK'
    yield FIXED.replace('i+OFF', 'i+5'), 'E24'
    yield FIXED.replace('i+OFF', 'i-1'), 'E16'
    yield FIXED.replace('i+OFF', 'i+0xffff_ffff_ffff_ffff'), 'E16'
    yield FIXED.replace('i+OFF', 'i+i'), 'E02'
    yield FIXED.replace('i+OFF', 'i+4+1'), 'E02'
    yield FIXED.replace('i+OFF', 'i+%4'), 'E02'
    yield FIXED.replace('i+OFF', 'i+b[0]'), 'E02'
    yield FIXED.replace('edit view', 'loan view').replace('write(a), ', ''), 'E98'
    yield FIXED.replace('0..60', '0..0').replace('i+OFF', 'i+64'), 'E24'
    yield FIXED.replace('i+OFF', 'i+3'), 'E72'
    yield FIXED.replace('const OFF:u32=4;', 'enum Slot:u32 { A=4; } const OFF:Slot=Slot.A;'), 'E55'
    yield (
        FIXED.replace('const OFF:u32=4;', 'module hw {pub const OFFSET:u32=4;} use hw::OFFSET as OFF;'),
        'OK',
    )
    yield (
        FIXED.replace('const OFF:u32=4;', 'module hw {pub const OFFSET:u64=4;}').replace(
            'i+OFF', 'i+hw::OFFSET'
        ),
        'OK',
    )
    yield (
        'proc p(q:slot<u32,4>)->u32 uses[publish(q) on 0]{for i in 0..3{stage q[i+1]=i;}publish q->0;}',
        'E02',
    )
    yield (
        'proc p(a:edit view<u32,8>)->u32 uses[read(a),write(a)]{for i in 0..7{for j in 0..2{a[i+1]^=j;}}return 0;}',
        'OK',
    )


class DisplacedTests(unittest.TestCase):
    def test_examples(self):
        for text, expected in shifted_cases():
            with self.subTest(text=text):
                try:
                    compile_source(text, loops='keep').ir
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_checked_copies_and_repeated_updates(self):
        expanded = '\n'.join(f'store a[{i + 4}]=b[{i}];' for i in range(60))
        plain = FIXED.replace('for i in 0..60 { store a[i+OFF]=b[i]; }', expanded)
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            ref, _ = compile_with_proofs(plain, target)
            derived, proofs = compile_with_proofs(FIXED, target)
            self.assertEqual(derived.ir, ref.ir)
            for mode in POLICIES:
                typed, checked = compile_with_proofs(FIXED, target, loops=mode)
                self.assertEqual(checked[0].query, proofs[0].query)
                self.assertEqual(derived.llvm_ir(loops=mode), typed.ir)
                if mode != 'expand':
                    self.assertIn('!llvm.loop !', typed.ir)
        nested, code = list(shifted_cases())[-1]
        mod = compile_source(nested, loops='keep')
        self.assertIn('add i64 %lb1.i, 1', mod.ir)
        self.assertEqual(run(mod, 'p', [[0] * 8])['objects']['a'], [0] + [1] * 7)

    def test_dynamic_paths_and_high_induction(self):
        mod = compile_source(SHIFTED, loops='4')
        for n in (0, 1, 2, 3, 4, 5, 59, 60, 61, 1 << 32, (1 << 64) - 1):
            values = list(range(60))
            out = run(mod, 'shifted', [[9] * 64, values, n])
            k = n if n <= 60 else 0
            self.assertEqual(out['objects']['a'], [9] * 4 + [i ^ 9 for i in range(k)] + [9] * (60 - k))
            self.assertEqual(out['result'], int(n > 60))
        high = run(mod, 'rebased', [[0] * 17, 0])
        self.assertEqual(high['objects']['d'], list(range((1 << 64) - 18, (1 << 64) - 1)))
        self.assertRegex(mod.ir, r'sub i64 %lb\d+\.i, 18446744073709551598')
