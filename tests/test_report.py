"""Reporting must preserve status, retain diagnostics and avoid clobbering test history."""
from contextlib import redirect_stdout
from datetime import datetime, timezone
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from verification.report import ROOT, capture, normalize, render

TIME = datetime(2026, 12, 28, 12, 0, tzinfo=timezone.utc)
TOOLS = ('abc', '', {'Python': '3.13', 'cc': 'name|version'})


class ReportTests(unittest.TestCase):
    def test_module_corpora_do_not_inherit_the_last_file_name(self):
        log = """$ python3 -B verification/wasm.py --rust
$ python3 -B -m verification.arithmetic.logic
PASS debug: 480 cases, 480 identical IR, 0 identical codes and positions (0 error codes)
$ python3 -B -m verification.arithmetic.saved_flags
i32: 70470 executions, {}
PASS release: 3888 cases, 435 identical IR, 3453 identical codes and positions (2 error codes)
typed: 138278 executions, {}
PASS debug: 12000 cases, 1411 identical IR, 10589 identical codes and positions (3 error codes)
captures: 40000 executions, {}
PASS release: 10000 cases, 5000 identical IR, 5000 identical codes and positions (1 error codes)
$ python3 -B -m verification.arithmetic.when_flags
PASS debug: 6000 cases, 3600 identical IR, 2400 identical codes and positions (1 error codes)
$ python3 -B -m verification.arithmetic.when_state
PASS release: 12000 cases, 1312 identical IR, 10688 identical codes and positions (3 error codes)
"""
        text=render(log, ['--rust'], TIME, 0, 0, TOOLS)
        self.assertIn('| Короткое замыкание | debug | 480 |', text)
        self.assertIn('| Сохранённые условия · i32 | release | 3888 |', text)
        self.assertIn('| Сохранённые условия · логические операнды | debug | 12000 |', text)
        self.assertIn('| Сохранённые условия · захват условия | release | 10000 |', text)
        self.assertIn('| Результаты when | debug | 6000 |', text)
        self.assertIn('| Изменения после when | release | 12000 |', text)
        self.assertNotIn('| wasm |', text)

    def test_history_evidence_keeps_corpus_names_and_source_pairs(self):
        log = """$ python3 -B verification/observations.py --rust
PASS retry observations: 140 cases, {}
PASS release: 140 cases, 54 identical IR, 86 identical codes and positions (7 error codes)
PASS observations: 74 claims replayed in 2 encodings, including a 256-attempt history
PASS observations aarch64: 10 interfaces unchanged, 40 identical IR, assembly and ELF pairs with and without ensures
PASS observations riscv64: 10 interfaces unchanged, 40 identical IR, assembly and ELF pairs with and without ensures
"""
        text = render(log, ['--rust'], TIME, 0, 0, TOOLS)
        self.assertIn('| История acquire | release | 140 | 54 | 86 |', text)
        self.assertIn('Повторено условий — 74', text)
        self.assertIn('В 80 парах', text)

    def test_postconditions_are_counted_separately(self):
        log = ('PASS contract corpus: 8 programs, 3 accepted, 11 clauses proved, '
               '2 false, 1 undefined, 2 static errors\n')
        text = render(log, [], TIME, 0, 0, TOOLS)
        self.assertIn('принято 3 из 8 программ', text)
        self.assertIn('Доказано условий — 11', text)
        self.assertIn('ложных условий — 2, неопределённых выражений — 1', text)
        self.assertNotIn('UNSAT —', text)

    def test_summary_is_based_on_recorded_events(self):
        log = '''Ran 3 tests in 0.1s
test result: ok. 0 passed; 0 failed
test result: ok. 4 passed; 0 failed
PASS release: 19 cases, 10 identical IR, 9 identical codes and positions (3 error codes)
ipc_extra mismatch: UNSAT (all 2^64 defined inputs)
PASS sq_space mismatch: UNSAT (3 x u32)
PASS mutant cq_space (wrong): SAT head=0x00000000
PASS EL0 UEFI/ACPI A2 16K 12 vCPU: AID Language IPC OK 262144, init passed=584, exit=0, done=ok
PASS: complete experiment
'''
        text = render(log, ['--rust'], TIME, 2.5, 0, TOOLS)
        self.assertIn('успех, код 0', text)
        self.assertIn('Python — 3', text)
        self.assertIn('Cargo — 4', text)
        self.assertIn('| Отдельный прогон | release | 19 | 10 | 9 |', text)
        self.assertIn('UNSAT — 2', text)
        self.assertIn('SAT — 1', text)
        self.assertIn('| UEFI/ACPI | A2 | 16K | 12 | 262144 | 584 |', text)
        self.assertIn('name&#124;version', text)

    def test_includes_both_fusion_limit_series(self):
        log = ('PASS all 32 limits in u32: 64 UNSAT results, both IR variants\n'
               'PASS all 64 limits in u64: 128 UNSAT results, both IR variants\n'
               'PASS A64 O2 sq_space acquire mismatch: UNSAT (11 instructions)\n')
        self.assertIn('UNSAT — 193.', render(log, [], TIME, 0, 0, TOOLS))

    def test_failure_after_ir(self):
        log = '$ python3 -B aidc.py raw input\nRunning tests/ (no skips allowed)\nFAILED\n'
        text = render(log, [], TIME, 0, 1, TOOLS)
        self.assertIn('ошибка, код 1', text)
        self.assertIn('Последний этап — `модульные тесты Python`', text)
        self.assertNotIn('Подтверждённые загрузки', text)

    def test_missing_git_does_not_assume_an_unversioned_directory(self):
        text = render('PASS: portable checks', ['--portable'], TIME, 0, 0, (None, None, {}))
        self.assertIn('неизвестной ревизией Git', text)
        self.assertNotIn('вне Git', text)

    def test_live_totals_come_from_clean_guest_checks(self):
        log = ('PASS LIVE direct A0 4 vCPU: sq=4651 cq=4651 wake=3 rings=0 polls=0 user_leaked=0\n'
               'PASS LIVE UEFI/ACPI A2 12 vCPU: sq=4651 cq=4651 wake=9 rings=0 polls=0 user_leaked=0\n')
        text = render(log, ['--live'], TIME, 0, 0, TOOLS)
        self.assertIn('| direct | A0 | 4 | 4651 | 4651 | 3 |', text)
        self.assertIn('| UEFI/ACPI | A2 | 12 | 4651 | 4651 | 9 |', text)
        marker = '@aid:user name=init text="AID fixed n=8 sq_checks=4129 cq_checks=4130"\n'
        fixed = render(marker * 2 + log, ['--live', '--specialized'], TIME, 0, 0, TOOLS)
        self.assertIn('8258 вызовов выбора строки SQ и 8260 вызовов', fixed)
        probes = ('@aid:user name=init text="AID modular n=8 calls=4 ready=3 exhausted=1"\n'
                  '@aid:user name=init text="AID modular n=8 calls=8 ready=3 exhausted=5"\n')
        summary = render(probes + log, ['--live', '--modular'], TIME, 0, 0, TOOLS)
        self.assertIn('выполнено 12 вызовов `observe_cq`. Готовых ответов — 6, исчерпаний четырёх попыток — 6.', summary)
        missing = render(log, ['--live', '--modular'], TIME, 0, 0, TOOLS)
        self.assertNotIn('observe_cq', missing)
        bad = render(log.replace('rings=0', 'rings=1'), ['--live'], TIME, 0, 1, TOOLS)
        self.assertNotIn('## Живые кольца', bad)

    def test_untrusted_output_stays_in_code_block(self):
        text = render('```\n# example\n```', [], TIME, 0, 1, TOOLS)
        self.assertIn('````text\n```\n# example\n```\n````', text)

    def test_known_paths_are_shortened(self):
        with TemporaryDirectory() as work:
            core = Path(work) / 'aid core'
            log = normalize(f'{ROOT}/aidc.py\n{core}/abi\n{work}/ipc.ll', core)
            self.assertEqual(log, '<project>/aidc.py\n../aid-core/abi\n<temp>/ipc.ll')

    def test_capture_handles_failure_and_preserves_old_file(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            script = root / 'verify.py'
            script.write_text('import sys\nprint("reason", file=sys.stderr)\nsys.exit(17)\n')
            args = SimpleNamespace(report=root / 'reports/out.md', aid_core=None, rust=False, portable=False,
                                   cross=False, qemu=False, uefi=False, live=False)
            with patch('verification.report.ROOT', root), patch('verification.report.metadata', return_value=TOOLS):
                with redirect_stdout(StringIO()):
                    self.assertEqual(capture(args), 17)
                before = args.report.read_text()
                self.assertIn('ошибка, код 17', before)
                self.assertIn('reason', before)
                with self.assertRaises(FileExistsError):
                    capture(args)
                self.assertEqual(args.report.read_text(), before)
