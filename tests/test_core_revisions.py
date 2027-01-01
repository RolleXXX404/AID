"""Pin selection, failure preservation and report provenance without a real guest."""

from contextlib import redirect_stdout
from datetime import datetime, timezone
from io import StringIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from verification import aid_core, report
from verification.core_revisions import NOTIFICATION_REVISION, PINS, REVISION, local_object


class RevisionTests(unittest.TestCase):
    def test_only_local_exact_objects(self):
        with TemporaryDirectory() as work, patch('verification.core_revisions.subprocess.run') as cmd:
            root = Path(work)
            cmd.return_value.stdout = b'commit\n'
            for bad in ('HEAD', 'main', REVISION[:7], '0' * 40, REVISION + '^'):
                with self.assertRaises(ValueError):
                    local_object(root, bad)
                with self.assertRaises(ValueError):
                    aid_core.snapshot(root, root, revision=bad)
            cmd.assert_not_called()
            self.assertFalse((root / 'aid-core').exists())
            for key, rev in PINS.items():
                self.assertEqual(key, rev[:7])
                for path in (None, root / 'snapshot.tar'):
                    local_object(root, rev, archive=path)
                    args, kwargs = cmd.call_args
                    action = args[0]
                    self.assertEqual(action[:4], ['git', '--no-replace-objects', '-C', root.resolve()])
                    self.assertEqual(action[4], 'cat-file' if path is None else 'archive')
                    self.assertEqual(action[-1], rev)
                    self.assertEqual(kwargs['env']['GIT_NO_LAZY_FETCH'], '1')
                    self.assertEqual(kwargs['env']['GIT_ALLOW_PROTOCOL'], 'file')
                    self.assertEqual(kwargs['env']['GIT_TERMINAL_PROMPT'], '0')
            cmd.return_value.stdout = b'tree\n'
            with self.assertRaisesRegex(ValueError, 'not a local'):
                local_object(root, REVISION)
            cmd.side_effect = subprocess.CalledProcessError(1, ['git'])
            with self.assertRaisesRegex(ValueError, NOTIFICATION_REVISION):
                local_object(root, NOTIFICATION_REVISION)
            self.assertEqual(cmd.call_count, 6)

    def test_default_and_explicit_selection(self):
        for args, revision in (
            ([], REVISION),
            (['--revision', '029271e'], REVISION),
            (['--revision', '23f58dc'], NOTIFICATION_REVISION),
        ):
            with (
                patch.object(sys, 'argv', ['aid_core.py', 'local', *args]),
                patch.object(aid_core, 'snapshot') as archive,
                patch.object(aid_core, 'compare_host') as host,
            ):
                aid_core.main()
                self.assertEqual(archive.call_args.kwargs['revision'], revision)
                self.assertEqual(archive.call_args.args[0], Path('local'))
                self.assertIs(host.call_args.args[0], archive.return_value)
                archive.assert_called_once()

    def test_verify_requires_a_matching_checkout(self):
        with TemporaryDirectory() as work:
            for args in (
                ['--aid-core-revision', '23f58dc'],
                ['--aid-core', work, '--aid-core-revision', 'HEAD'],
                ['--aid-core', work, '--aid-core-revision', '23f58dc'],
            ):
                result = subprocess.run(
                    [sys.executable, '-B', report.ROOT / 'verify.py', *args],
                    capture_output=True,
                    timeout=30,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn(b'Running tests/', result.stdout)
                if args[0] == '--aid-core' and args[-1] == '23f58dc':
                    self.assertIn(NOTIFICATION_REVISION.encode(), result.stderr)

    def test_report_forwards_selection_and_validates_actual_revision(self):
        for selection, actual, code, want in (
            (None, [REVISION], 0, 0),
            ('23f58dc', [NOTIFICATION_REVISION], 0, 0),
            ('23f58dc', [REVISION], 0, 1),
            ('23f58dc', [], 0, 1),
            ('23f58dc', [NOTIFICATION_REVISION] * 2, 0, 1),
            (None, [NOTIFICATION_REVISION], 0, 1),
            ('23f58dc', [], 17, 17),
        ):
            with self.subTest(selection=selection, actual=actual, code=code), TemporaryDirectory() as work:
                root = Path(work)
                core = root / 'private-checkout'
                flags = ['--aid-core', str(core.resolve())]
                if selection:
                    flags.extend(('--aid-core-revision', selection))
                program = 'import sys\n' + f'assert sys.argv[1:] == {flags!r}\nprint(*sys.argv[1:])\n'
                for rev in actual:
                    program += f'print("aid-core {rev} (Git archive)")\n'
                (root / 'verify.py').write_text(program + f'raise SystemExit({code})\n')
                args = SimpleNamespace(
                    report=root / 'report.md', aid_core=core, aid_core_revision=selection
                )
                with (
                    patch.object(report, 'ROOT', root),
                    patch.object(report, 'metadata', return_value=('abc', '', {})),
                    redirect_stdout(StringIO()),
                ):
                    self.assertEqual(report.capture(args), want)
                result = args.report.read_text()
                self.assertNotIn('private-checkout', result)
                self.assertIn(f'код {want}', result)
                if selection:
                    self.assertIn('--aid-core ../aid-core-current --aid-core-revision 23f58dc', result)
                if want == 1:
                    self.assertIn('expected one AID Core archive', result)

    def test_failed_poll_is_visible_in_the_summary(self):
        line = '@poll ok_bits=111 sq_advanced=4489 missing=no_bad_link\n'
        text = report.render(
            line * 2, [], datetime(2027, 1, 1, tzinfo=timezone.utc), 1.0, 1, ('abc', '', {})
        )
        summary = text.split('## Вывод')[0]
        self.assertIn('ошибка, код 1', summary)
        self.assertEqual(summary.count('no_bad_link'), 1)
        self.assertIn('ok_bits=111', summary)
        self.assertIn('sq_advanced=4489', summary)
