"""Regression tests for the ABI and QEMU checks. No external checkout required."""
from pathlib import Path
import json
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from aidllvm import emit
from verification.aid_core import example_ir
from verification.el0 import MARKER, UEFI, aidctl, check_report, check_stock, install_probe, poll_details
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
    def test_poll_details_survive_truncated_standard_output(self):
        with TemporaryDirectory() as work:
            root = Path(work)
            path = root / 'target/aidctl/last-report.json'
            path.parent.mkdir(parents=True)

            def failing(*args, **kwargs):
                line = '@aid:user name=init text="@poll ok_bits=103 sq_advanced=1312"'
                path.write_text(json.dumps({'data': {'log': [line]}}))
                return subprocess.CompletedProcess(args, 1, stdout='unrelated\n' * 50)

            with patch('verification.el0.subprocess.run', side_effect=failing):
                with self.assertRaisesRegex(RuntimeError, 'ok_bits=103 sq_advanced=1312 missing=seen,no_bad_link'):
                    aidctl(root, {}, 'run')
            self.assertEqual(len(poll_details(path, ['@poll ok_bits=103 sq_advanced=1312'])), 1)
            path.write_text('{')
            self.assertEqual(poll_details(path, ['@poll ok_bits=128 sq_advanced=0']), [])
            self.assertEqual(poll_details(path, ['@poll ok_bits=123 sq_advanced=12']),
                             ['@poll ok_bits=123 sq_advanced=12 missing=laps'])

    def setUp(self):
        self.log = [
            '@aid:mm mmu=on early=1 el=1 granule=4K',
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
                'hw': {'cores': '1', 'probed': '1', 'granule': '4K', 'sys_level': 'A0'},
                'boot': {'mode': 'K', 'el': '1', 'image': 'A0'},
                'cpus': [{'n': '0', 'model': 'Cortex-A53 r0p4'}], 'log': self.log,
            },
        }

    def test_success(self):
        self.assertEqual(check_report(self.report, 1), 595)

    def test_control_and_client_are_not_interchangeable(self):
        with self.assertRaisesRegex(ValueError, 'client present'):
            check_stock(self.report, 1)
        del self.log[2]
        self.assertEqual(check_stock(self.report, 1), 595)
        with self.assertRaisesRegex(ValueError, 'guest event'):
            check_report(self.report, 1)
        self.log.insert(2, '@aid:user name=init text="AID live FAIL"')
        with self.assertRaisesRegex(ValueError, 'client present'):
            check_stock(self.report, 1)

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
        self.log.append(self.log[2])
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            check_report(self.report, 1)

    def test_wrong_origin(self):
        self.log[2] = self.log[2].replace('name=init', 'name=echo')
        with self.assertRaisesRegex(ValueError, 'exactly one'):
            check_report(self.report, 1)

    def test_inconsistent_granule_or_cpu(self):
        data = self.report['data']
        data['hw']['granule'] = '16K'
        with self.assertRaisesRegex(ValueError, 'granule'):
            check_report(self.report, 1)
        data['hw']['granule'] = '4K'
        data['cpus'][0]['model'] = 'Neoverse-N2 r0p3'
        with self.assertRaisesRegex(ValueError, 'CPU model'):
            check_report(self.report, 1)

    def test_uefi_requires_firmware_handoff_and_acpi(self):
        data = self.report['data']
        data['image']['level'] = 'A2'
        data['hw'].update(sys_level='A2', granule='16K')
        data['boot'].update(mode='H', el='2', image='A2')
        data['cpus'][0]['model'] = 'Neoverse-N2 r0p3'
        data['platform'] = {'model': 'ACPI: BOCHS BXPC'}
        self.log[0] = '@aid:mm mmu=on early=1 el=2 granule=16K'
        self.log[:0] = ['aid-boot: AID UEFI loader', '@aid:handoff kind=uefi regions=9 dropped=0']
        self.assertEqual(check_report(self.report, 1, UEFI), 595)
        data['platform']['model'] = 'virt'
        with self.assertRaisesRegex(ValueError, 'handoff'):
            check_report(self.report, 1, UEFI)
        data['platform']['model'] = 'ACPI: BOCHS BXPC'
        self.log[1] = '@aid:handoff kind=uefi regions=9 dropped=1'
        with self.assertRaisesRegex(ValueError, 'handoff'):
            check_report(self.report, 1, UEFI)
