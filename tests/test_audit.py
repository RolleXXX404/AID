"""Definitions come from the ELF table. External imports still require nm."""
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from aidllvm import emit
from audit import _function_table, closed, imports
from check import compile_source
from objectinfo import elf_sections

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / 'examples/queue.aid').read_text(encoding='utf-8')
OBJECT = emit(compile_source(SOURCE).ir, 'aarch64', 'obj')
UNDEFINED = 'declare i32 @external_symbol()\ndefine i32 @use() { %r = call i32 @external_symbol() ret i32 %r }'
WEAK = 'declare extern_weak i32 @weak_symbol()\ndefine ptr @address() { ret ptr @weak_symbol }'


class AuditTests(unittest.TestCase):
    def test_exact_native_profiles_retain_the_import_check(self):
        for target in ('aarch64', 'x86_64', 'riscv64'):
            obj = emit(compile_source(SOURCE, target).ir, target, 'obj')
            with self.subTest(target=target), patch('audit.subprocess.run', wraps=subprocess.run) as nm:
                self.assertIs(_function_table(obj), False)
                closed(obj)
                self.assertEqual([x.args[0][:2] for x in nm.call_args_list], [['nm', '--undefined-only']])

    def test_unknown_definitions_use_both_nm_checks(self):
        data = emit('@data_only = global i32 1', 'aarch64', 'obj')
        self.assertIsNone(_function_table(data))
        with patch('audit.subprocess.run', wraps=subprocess.run) as nm:
            closed(data)
            self.assertEqual([x.args[0][1] for x in nm.call_args_list],
                             ['--defined-only', '--undefined-only'])

    def test_strong_and_weak_imports_are_never_closed(self):
        for target in ('aarch64', 'x86_64', 'riscv64'):
            for ir, name in ((UNDEFINED, 'external_symbol'), (WEAK, 'weak_symbol')):
                obj = emit(ir, target, 'obj', 2)
                with self.subTest(target=target, symbol=name):
                    self.assertIs(_function_table(obj), True)
                    self.assertIn(name, imports(obj))
                    with self.assertRaisesRegex(ValueError, name):
                        closed(obj)

    def test_empty_external_report_cannot_hide_a_reference(self):
        obj = emit(UNDEFINED, 'aarch64', 'obj')
        with patch('audit.subprocess.run', return_value=subprocess.CompletedProcess([], 0, '', '')):
            with self.assertRaisesRegex(RuntimeError, 'missing'):
                closed(obj)

    def test_tool_error_and_truncated_headers_fail(self):
        for result in (subprocess.CompletedProcess([], 0, '', 'warning'),
                       subprocess.CompletedProcess([], 1, '', '')):
            with patch('audit.subprocess.run', return_value=result):
                with self.assertRaisesRegex(RuntimeError, 'nm'):
                    closed(OBJECT)
        table, = [s for s in elf_sections(OBJECT, 'aarch64') if s.kind == 2]
        bad = bytearray(OBJECT)
        bad[table.offset] = 1
        for data in (OBJECT[:6], OBJECT[:85], bytes(bad)):
            with self.assertRaises(ValueError):
                closed(data)
