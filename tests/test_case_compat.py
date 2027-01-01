"""Comparison must preserve definite differences and inconclusive results."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from verification import case_compat as cc
from verification import local_control

TIMEOUT = 'E74 1 4'
DIAGNOSTIC = 'E72 2 7'


def outcome(ir):
    digest = 'OK ' + sha256(ir).hexdigest()
    return digest, digest, ir


class CompareFixtures(unittest.TestCase):
    def test_control_reads_only_a_local_revision_into_empty_scratch(self):
        with TemporaryDirectory() as name, patch.object(local_control.subprocess, 'check_output') as read:
            root = Path(name)
            for bad in ('HEAD', '18d86d7', '--output=x', 'x' * 40):
                with self.assertRaises(ValueError):
                    local_control.extract(root, bad)
            file = root / 'source.aid'
            file.write_text('retained')
            with self.assertRaises(ValueError):
                local_control.extract(root, cc.BASE)
            self.assertEqual(file.read_text(), 'retained')
            read.assert_not_called()
            file.unlink()
            read.return_value = b'archive'
            with patch.object(local_control.subprocess, 'run') as unpack:
                local_control.extract(root, cc.BASE)
            command = read.call_args.args[0]
            self.assertEqual(command[-1], cc.BASE)
            self.assertIn('--no-replace-objects', command)
            self.assertIn('archive', command)
            env = read.call_args.kwargs['env']
            self.assertEqual(env['GIT_NO_LAZY_FETCH'], '1')
            self.assertEqual(env['GIT_ALLOW_PROTOCOL'], 'file')
            self.assertEqual(unpack.call_args.kwargs['cwd'], root)
            self.assertEqual(unpack.call_args.kwargs['input'], b'archive')

    def test_rust_frames_must_be_exact(self):
        body = '/* слово */'.encode()
        with patch.object(cc.subprocess, 'check_output', return_value=b'OK 3\nabc') as invoke:
            self.assertEqual(cc.rust('runner', body, 8, 'riscv64'), outcome(b'abc')[1:])
            self.assertEqual(invoke.call_args.kwargs['input'], f'riscv64 {len(body)}\n'.encode() + body)
        with patch.object(cc.subprocess, 'check_output', return_value=b'E74 1 4\n'):
            self.assertEqual(cc.rust('runner', body, 1, 'aarch64'), (TIMEOUT, None))
        for reply in (
            b'',
            b'OK 0\n',
            b'OK 2\na',
            b'OK 1\nab',
            b'OK 1\naOK 1\nb',
            b'E74 1 0\n',
            b'E74 1 4\nextra',
            b'E74 1 4',
            b'UNKNOWN\n',
        ):
            with self.subTest(reply=reply), patch.object(cc.subprocess, 'check_output', return_value=reply):
                with self.assertRaises(ValueError):
                    cc.rust('runner', body, 8, 'aarch64')

    def test_timeout_does_not_conceal_a_definite_difference(self):
        good = outcome(b'first')
        changed = outcome(b'second')
        bad = DIAGNOSTIC, DIAGNOSTIC, None
        timeout = TIMEOUT, TIMEOUT, None
        for first, second, result in (
            (good, good, 'identical_ir'),
            (good, changed, 'changed_ir'),
            (bad, bad, 'same_refusal'),
            (bad, good, 'different_decision'),
            (bad, ('E72 2 8', 'E72 2 8', None), 'different_decision'),
            (timeout, timeout, 'unknown'),
            (timeout, good, 'unknown'),
            ((TIMEOUT, DIAGNOSTIC, None), bad, 'unknown'),
            ((TIMEOUT, DIAGNOSTIC, None), (good[0], TIMEOUT, None), 'different_decision'),
            (timeout, (DIAGNOSTIC, good[1], good[2]), 'mismatch'),
            (timeout, (changed[0], good[1], good[2]), 'mismatch'),
        ):
            with self.subTest(expected=result):
                self.assertEqual(cc.classify(first, second), result)
                self.assertEqual(cc.classify(second, first), result)
        counts = Counter(identical_optimized=6, same_refusal=44)
        self.assertEqual(cc.status(counts), 0)
        counts['unknown'] += 1
        self.assertEqual(cc.status(counts), 3)
        for key in ('mismatch', 'different_optimized', 'different_decision'):
            self.assertEqual(cc.status(counts + Counter({key: 1})), 1)

    def test_manifest_binds_paths_and_contents_and_excludes_links(self):
        with TemporaryDirectory() as work, patch.object(cc, 'PROJECTS', ('Sample',)):
            root = Path(work)
            path = root / 'Sample/src/fixture.aid'
            path.parent.mkdir(parents=True)
            data = b'proc f()->bool uses[]{return true;}'
            key = 'Sample/src/fixture.aid'
            digest = sha256(f'{sha256(data).hexdigest()}  {key}\n'.encode()).hexdigest()
            with patch.object(cc, 'MANIFEST', digest):
                path.write_bytes(data)
                self.assertEqual(cc.fixtures(root), {key: data})
                path.write_bytes(data + b' ')
                with self.assertRaises(ValueError):
                    cc.fixtures(root)
                path.write_bytes(data)
                other = path.rename(root / 'Sample/other.aid')
                with self.assertRaises(ValueError):
                    cc.fixtures(root)
                other.rename(root / 'hidden')
                path.symlink_to(root / 'hidden')
                with self.assertRaises(ValueError):
                    cc.fixtures(root)
