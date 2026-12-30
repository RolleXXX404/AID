"""Clang 19 integration controls for the optional C entry profile."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest import TestCase
from unittest.mock import patch

from aidllvm import TARGETS
from check import compile_source
from mutation_model import Inconclusive
from verification.handoff import Rejected
from verification.handoff.adapter import bind_adapter
from verification.handoff.plan import analyze, read_plan

ROOT = Path(__file__).resolve().parents[2]
LAB = ROOT / 'verification/lab'
AID = (LAB / 'Handoff.aid').read_text('ascii')
TEXT = (LAB / 'Handoff.json').read_text('ascii')
CODE = (LAB / 'Handoff.c').read_bytes()
EXITS = {'done': 0, 'reject': 1}


def compile_entry(code, *, target='aarch64', source=AID, text=TEXT, exits=None):
    module = compile_source(source, target=target)
    plan, contract, _, _ = read_plan(source, module, text)
    units = {name: (source, module) for name in module.exports}
    return bind_adapter(plan, contract, units, exits or EXITS, code)


class EntryTests(TestCase):
    def test_only_a_positive_result_returns_ir(self):
        wrong = TEXT.replace('"upper": 255', '"upper": 254')
        report = analyze(AID, wrong, adapter=CODE, exits=EXITS)
        self.assertEqual(report['status'], 'counterexample')
        self.assertNotIn('adapter_ir', report)
        weak = TEXT.replace('"upper": 255', '"upper": 256')
        with self.assertRaises(Inconclusive):
            analyze(AID, weak, adapter=CODE, exits=EXITS)

    def test_area_named_entry_does_not_confuse_the_first_block(self):
        data = TEXT.replace('"source": [', '"entry": [').replace(': "source"', ': "entry"')
        bound = compile_entry(CODE.replace(b'source', b'entry'), text=data)
        self.assertEqual(bound.report['binding']['status_edges'], 4)

    def test_all_targets_both_widths_orientations_and_maximum_return(self):
        doc = json.loads(TEXT)
        for area in doc['areas']:
            area['width'] = 64
        wide = CODE.replace(b'uint32_t *', b'uint64_t *')
        nested = (
            b"""uint32_t handoff(const uint32_t *source, uint32_t *pool) {
            if (fill(pool + 1, source[0]) == 0) {
                if (take(pool + 2) == 0) return 4294967295u;
            }
            return 1;
        }
        """.rstrip()
            + b'\n'
        )
        for target in TARGETS:
            normal = compile_entry(CODE, target=target)
            self.assertEqual(normal.report['binding']['status_edges'], 4)
            self.assertEqual('call signext i32' in normal.ir, target == 'riscv64')
            large = compile_entry(
                wide, target=target, source=AID.replace('u32', 'u64'), text=json.dumps(doc)
            )
            self.assertIn('load i64', large.ir)
            self.assertIn('call i64', large.ir)
            check = compile_entry(nested, target=target, exits={'done': 2**32 - 1, 'reject': 1})
            self.assertNotEqual(normal.report['ir_sha256'], check.report['ir_sha256'])

    def test_nonzero_acceptance_and_scalar_literal(self):
        source = AID.replace('result == 0', 'result == 7').replace('result != 0', 'result != 7')
        source = source.replace('return 0;', 'return 7;')
        plan = json.loads(TEXT)
        for stage in plan['calls'].values():
            stage['accepted'] = 7
        for step in plan['steps'][:2]:
            step['test'] = 7
        code = CODE.replace(b'!= 0', b'!= 7')
        compile_entry(code, source=source, text=json.dumps(plan))
        with self.assertRaisesRegex(Rejected, 'different status'):
            compile_entry(CODE, source=source, text=json.dumps(plan))
        fixed = deepcopy(plan)
        fixed['areas'].pop(0)
        fixed['links'].pop(0)
        fixed['steps'][0]['args'][1] = 2**32 - 1
        fixed['fixed'] = [{'destination': 'prepare', 'argument': 'x', 'value': 2**32 - 1}]
        literal = code.replace(b'const uint32_t *source, ', b'').replace(b'source[0]', b'4294967295u')
        compile_entry(literal, source=source, text=json.dumps(fixed))
        with self.assertRaisesRegex(Rejected, 'different arguments'):
            compile_entry(literal.replace(b'4294967295u', b'0'), source=source, text=json.dumps(fixed))

    def test_false_exit_even_when_failing_take_is_impossible_with_actual_fill(self):
        for old, new in [
            (b'pool + 2', b'pool + 1'),
            (b'pool + 2', b'pool + 3'),
            (b'pool + 1', b'pool'),
            (b'source[0]', b'pool[0]'),
            (b'source[0]', b'255'),
            (b'!= 0', b'== 0'),
            (b'!= 0', b'!= 1'),
            (b'2) != 0) return 1;', b'2) != 0) return 2;'),
            (b'    if (take(pool + 2) != 0) return 1;\n', b''),
            (b'if (take', b'take(pool + 2); if (take'),
        ]:
            with self.subTest(old=old, new=new), self.assertRaises((Rejected, Inconclusive)):
                compile_entry(CODE.replace(old, new, 1))

    def test_absence_of_compiler_evidence_is_inconclusive(self):
        with patch('verification.handoff.adapter._library', side_effect=RuntimeError('absent')):
            with self.assertRaisesRegex(Inconclusive, 'LLVM 19.1'):
                compile_entry(CODE)
        with patch('verification.handoff.adapter.promote', side_effect=Inconclusive('LLVM')):
            with self.assertRaisesRegex(Inconclusive, 'LLVM'):
                analyze(AID, TEXT, adapter=CODE, exits=EXITS)
        with self.assertRaisesRegex(Inconclusive, 'compilation failed'):
            compile_entry(CODE.replace(b'0;', b';'))
        with self.assertRaisesRegex(Inconclusive, 'unused parameter'):
            compile_entry(CODE.replace(b'source[0]', b'0'))

    def test_cli_and_exact_bytes(self):
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / 'proof.json'
            path = Path(work) / 'handoff.c'
            path.write_bytes(CODE)

            def run(*extra):
                return subprocess.run(
                    [
                        sys.executable,
                        '-B',
                        ROOT / 'aidc.py',
                        'handoff',
                        LAB / 'Handoff.aid',
                        '--plan',
                        LAB / 'Handoff.json',
                        *extra,
                    ],
                    cwd=ROOT,
                    timeout=60,
                    capture_output=True,
                )

            flags = ['--adapter-c', path, '--exit-code', 'reject=1', '--exit-code', 'done=0']
            self.assertEqual(run(*flags, '--json', output).returncode, 0)
            report = json.loads(output.read_text())
            self.assertEqual((report['status'], report['version']), ('proved', 2))
            self.assertEqual(
                sha256(report['adapter_ir'].encode()).hexdigest(), report['adapter']['ir_sha256']
            )
            self.assertEqual(run(*flags, '--replay', output).returncode, 0)
            saved = output.read_bytes()
            report['adapter_ir'] = report['adapter_ir'].replace('i64 2', 'i64 1')
            self.assertNotEqual(
                sha256(report['adapter_ir'].encode()).hexdigest(), report['adapter']['ir_sha256']
            )
            output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
            self.assertNotEqual(run(*flags, '--replay', output).returncode, 0)
            output.write_bytes(saved)
            self.assertNotEqual(run('--replay', output).returncode, 0)
            path.write_bytes(CODE + b'\n')
            self.assertNotEqual(run(*flags, '--replay', output).returncode, 0)
            output.unlink()
            path.write_bytes(CODE.replace(b'pool + 2', b'pool + 3'))
            self.assertEqual(run(*flags, '--json', output).returncode, 1)
            self.assertFalse(output.exists())
            path.write_bytes(CODE.replace(b'0;', b';'))
            self.assertEqual(run(*flags, '--json', output).returncode, 2)
            self.assertFalse(output.exists())
            self.assertNotEqual(run(*flags[:2]).returncode, 0)
            self.assertNotEqual(run(*flags[2:]).returncode, 0)
            path.write_bytes(b' ' * 65537)
            self.assertEqual(run(*flags, '--json', output).returncode, 2)
            self.assertFalse(output.exists())
