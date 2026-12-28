"""Regression tests for the ABI and QEMU checks. No external checkout required."""
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from aidllvm import emit
from verification.aid_core import example_ir
from verification.el0 import MARKER, check_report, install_probe
from verification.ipc_elf import check_elf, extract_init


class IntegrationInputs(unittest.TestCase):
    def test_incompatible_ffi_rejected(self):
        changed = 'proc ipc_extra(x8: u32) -> u64 uses [] {return 1;}'
        with patch.object(Path, 'read_text', return_value=changed):
            with self.assertRaisesRegex(ValueError, 'FFI'):
                example_ir('ipc', 'aarch64')

    def test_known_instructions_and_negative_control(self):
        good = emit(example_ir('ipc', 'aarch64'), 'aarch64', 'obj', 2)
        self.assertEqual(len(check_elf(good, linked=False)), 64)
        different = emit(example_ir('ipc', 'aarch64', mutant=True), 'aarch64', 'obj', 2)
        with self.assertRaisesRegex(ValueError, 'unreviewed|size'):
            check_elf(different, linked=False)
        with self.assertRaisesRegex(ValueError, 'ET_DYN'):
            check_elf(good, linked=True)

    def test_wrong_target(self):
        wrong = emit(example_ir('ipc', 'x86_64'), 'x86_64', 'obj', 2)
        with self.assertRaisesRegex(ValueError, 'AArch64'):
            check_elf(wrong, linked=False)

    def test_boot_package(self):
        # One 32-byte header, one entry and a short payload.
        header = struct.pack('<8sII16x', b'AIDPKG\0\x01', 112, 1)
        entry = struct.pack('<40sIIQQ', b'init', 1, 0, 96, 16)
        payload = bytes(range(16))
        self.assertEqual(extract_init(header + entry + payload), payload)
        for data in (header + entry, header + entry.replace(b'init', b'echo') + payload,
                     header + struct.pack('<40sIIQQ', b'init', 1, 0, 97, 16) + payload):
            with self.assertRaises(ValueError):
                extract_init(data)

    def test_overlay_requires_expected_source(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            main = root / 'user/init/src/main.rs'
            main.parent.mkdir(parents=True)
            main.write_text('mod extended;')
            with self.assertRaisesRegex(ValueError, 'layout'):
                install_probe(root, root / 'unused')
            self.assertEqual(main.read_text(), 'mod extended;')


class GuestReports(unittest.TestCase):
    def setUp(self):
        self.log = [
            '@aid:smp online=1 cores=1 failed=0 held=0',
            f'@aid:user name=init text="{MARKER}"',
            '@aid:user name=init text="проверки: пройдено 595, провалено 0; дескрипторов 242"',
            '@aid:init exit=0',
            '@aid:done status=ok',
        ]
        self.report = {
            'command': 'run', 'status': 'ok', 'exit_code': 0,
            'data': {
                'exit_code': 0, 'timed_out': False, 'done': {'status': 'ok'},
                'image': {'level': 'A0', 'profile': 'release'},
                'hw': {'cores': '1'}, 'cpus': [{}], 'log': self.log,
            },
        }

    def test_success(self):
        self.assertEqual(check_report(self.report, 1), 595)

    def test_every_event_is_required(self):
        for i in range(len(self.log)):
            self.report['data']['log'] = self.log[:i] + self.log[i + 1:]
            with self.subTest(line=i), self.assertRaises(ValueError):
                check_report(self.report, 1)

    def test_wrong_machine_or_timeout(self):
        with self.assertRaisesRegex(ValueError, 'vCPU'):
            check_report(self.report, 4)
        self.report['data']['timed_out'] = True
        with self.assertRaisesRegex(ValueError, 'timed out'):
            check_report(self.report, 1)

    def test_wrong_order_or_duplicate(self):
        self.log.reverse()
        with self.assertRaisesRegex(ValueError, 'order'):
            check_report(self.report, 1)
        self.log.reverse()
        self.log.append(self.log[1])
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            check_report(self.report, 1)

    def test_wrong_origin(self):
        self.log[1] = self.log[1].replace('name=init', 'name=echo')
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            check_report(self.report, 1)
