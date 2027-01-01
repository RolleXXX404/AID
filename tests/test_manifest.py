"""Local Git repositories only. Partial staging must never change published bytes."""

from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[1] / 'tools/manifest.py'


class Manifest(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.env = {k: v for k, v in os.environ.items() if not k.startswith('GIT_')}
        self.env.update(GIT_ALLOW_PROTOCOL='file', GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull)
        self.git('init', '-q')
        (self.root / 'tools').mkdir()
        self.script = self.root / 'tools/manifest.py'
        self.script.write_bytes(TOOL.read_bytes())
        self.ledger = self.root / 'SHA256SUMS'

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.root, env=self.env)

    def cli(self, rc, *args):
        p = subprocess.run(
            [sys.executable, '-B', self.script, *args],
            cwd=self.root / 'tools',
            env=self.env,
            capture_output=True,
            timeout=30,
        )
        self.assertEqual(p.returncode, rc, p.stderr)
        self.assertNotIn(b'Traceback', p.stderr)
        if rc:
            self.assertFalse(p.stdout)
        return p.stdout if not rc else p.stderr

    def write(self):
        self.cli(0, '--write')
        self.git('add', 'SHA256SUMS')
        self.cli(0, '--staged')

    def test_partial_stage_utf8_binary_and_exact_format(self):
        name = 'проверка с пробелами'
        sample = self.root / name
        contents = bytes(range(256)) * 8193
        sample.write_bytes(contents)
        (self.root / 'empty').touch()
        self.git('add', '--', name, 'empty')
        sample.write_text('unstaged', encoding='utf-8')
        (self.root / 'untracked').touch()
        self.write()
        first = self.ledger.read_bytes()
        self.assertEqual(
            first, (f'{sha256(b"").hexdigest()}  empty\n{sha256(contents).hexdigest()}  {name}\n').encode()
        )
        self.cli(1)
        self.cli(0, '--staged')
        sample.write_bytes(contents)
        self.cli(0)
        self.write()
        self.assertEqual(first, self.ledger.read_bytes())
        self.git('rm', '-q', '--cached', 'empty')
        self.cli(1, '--staged')
        self.write()
        self.cli(0)
        self.assertNotIn(b'  empty\n', self.ledger.read_bytes())

    def test_missing_extra_duplicate_and_outdated_rows(self):
        self.cli(1, '--write')
        (self.root / 'data').write_bytes(b'AID')
        self.git('add', 'data')
        self.cli(1)
        self.write()
        row = self.ledger.read_bytes()
        for bad in [b'', row * 2, row.replace(b'data', b'other'), row[:-1], row.upper()]:
            self.ledger.write_bytes(bad)
            self.cli(1)
            self.git('add', 'SHA256SUMS')
            self.cli(1, '--staged')
        self.write()
        (self.root / 'new').write_text('also tracked')
        self.git('add', 'new')
        self.cli(1)
        self.write()
        self.cli(0)

    def test_no_following_or_replacing_symlinks(self):
        other = self.root / 'outside'
        other.write_bytes(b'preserve')
        self.git('add', 'outside')
        self.ledger.symlink_to(other)
        self.cli(1, '--write')
        self.assertTrue(self.ledger.is_symlink())
        self.assertEqual(other.read_bytes(), b'preserve')
        self.ledger.unlink()
        (self.root / 'link').symlink_to(other)
        self.git('add', 'link')
        self.cli(1, '--write')
        self.assertFalse(self.ledger.exists())

    def test_disallow_ambiguous_names_and_unmerged_paths(self):
        for name in ('line\nbreak', 'dos\\separator', 'carriage\rreturn'):
            with self.subTest(path=name):
                (self.root / name).touch()
                self.git('add', '--', name)
                self.cli(1, '--write')
                self.git('rm', '--cached', '--', name)
        (self.root / 'main').touch()
        self.git('add', 'main')
        oid = self.git('rev-parse', ':main').strip()
        subprocess.run(
            ['git', 'update-index', '--index-info'],
            cwd=self.root,
            env=self.env,
            input=b'100644 ' + oid + b' 1\tbroken\n',
            check=True,
        )
        self.assertIn(b'unmerged path', self.cli(1, '--write'))
