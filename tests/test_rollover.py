"""Isolation and rollback checks for the disposable counter rollover experiment."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verification import rollover
from verification.el0 import source_stamp


class RolloverTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.kernel = self.root / rollover.RING
        self.client = self.root / rollover.CLIENT
        self.kernel.parent.mkdir(parents=True)
        self.client.parent.mkdir(parents=True)
        self.kernel.write_bytes(b'        g.pages = pages;\n        preexisting_init();\n'
                                b'        g.word(abi::ENTRIES).store(entries, Ordering::Release);\n')
        self.client.write_bytes((rollover.ROOT / 'verification/core/live.rs').read_bytes())
        self.before = self.kernel.read_bytes(), self.client.read_bytes(), source_stamp(self.root)
        digest = sha256(self.before[0]).hexdigest()
        self.enterContext(patch.object(rollover, 'ORIGINAL', digest))
        self.enterContext(contextlib.redirect_stdout(io.StringIO()))

    def check_restored(self):
        self.assertEqual(self.before, (self.kernel.read_bytes(), self.client.read_bytes(),
                                       source_stamp(self.root)))

    def test_only_initialization_and_client_opt_in_are_inserted(self):
        with rollover.seeded(self.root):
            kernel = self.kernel.read_text()
            self.assertEqual(kernel.replace(rollover.CHECK, '').replace(rollover.SEED, '').encode(),
                             self.before[0])
            self.assertLess(kernel.index(rollover.CHECK), kernel.index('preexisting_init'))
            self.assertLess(kernel.index('preexisting_init'), kernel.index(rollover.SEED))
            self.assertLess(kernel.index(rollover.SEED), kernel.index('abi::ENTRIES'))
            source = self.client.read_text()
            self.assertEqual(source.count(rollover.CLIENT_SEED), 1)
            self.assertLess(source.index(rollover.CLIENT_SEED), source.index('sys::RING_CREATE'))
        self.check_restored()

    def test_failed_boot_restores_both_files(self):
        with self.assertRaisesRegex(RuntimeError, 'boot failed'):
            with rollover.seeded(self.root):
                raise RuntimeError('boot failed')
        self.check_restored()

    def test_drift_during_run_is_detected_and_restored(self):
        for file in (self.kernel, self.client):
            with self.subTest(path=file.name), self.assertRaisesRegex(ValueError, 'during rollover'):
                with rollover.seeded(self.root):
                    file.write_bytes(b'changed')
            self.check_restored()

    def test_checkout_is_refused_before_any_source_change(self):
        (self.root / '.git').mkdir()
        with self.assertRaisesRegex(ValueError, 'disposable'):
            with rollover.seeded(self.root):
                self.fail('unexpected overlay')
        self.check_restored()

    def test_wrong_version_and_duplicate_markers_fail_closed(self):
        with self.assertRaisesRegex(ValueError, 'revision'):
            rollover.instrument(b'unexpected', self.before[1])
        with self.assertRaisesRegex(ValueError, 'layout'):
            rollover.instrument(self.before[0], self.before[1] * 2)
        self.check_restored()
