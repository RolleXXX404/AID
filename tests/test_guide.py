"""The offline manual must not promise examples rejected by the compiler."""

import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest

from aidguide import catalog, render
from check import compile_with_proofs
from diagnostics import HELP
from model import run
from sumsq import require_sumsq
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]


class GuideTests(unittest.TestCase):
    def test_examples_are_real_programs(self):
        topics, hints = catalog()
        self.assertEqual(hints, HELP)
        labels = set()
        seen = []
        for t in topics:
            with self.subTest(topic=t.name):
                self.assertTrue(t.text and t.example and t.title)
                self.assertTrue((ROOT / t.doc).is_file())
                self.assertTrue(t.doc.startswith('docs/'))
                self.assertEqual(t.example, render([t.name, '--example']))
                m, proofs = compile_with_proofs(t.example)
                self.assertTrue(m.exports)
                if t.name == 'sumsq':
                    self.assertEqual(require_sumsq(m, ['power'])['power']['elements'], 8)
                for key in (t.name, *t.aliases):
                    self.assertNotIn(key, labels)
                    self.assertEqual(key, key.lower())
                    labels.add(key)
                seen.extend(t.codes)
        self.assertEqual(sorted(seen), sorted(hints))
        self.assertEqual(len(topics), len(json.loads(render(['--json']))['topics']))

    def test_aliases_diagnostic_and_search(self):
        self.assertEqual(render(['ГРАНИЦЫ']), render(['bounds']))
        self.assertEqual(render(['before']), render(['observations']))
        self.assertEqual(render(['--list']), render([]))
        for code, hint in HELP.items():
            reply = json.loads(render([code.lower(), '--json']))
            self.assertEqual(reply['diagnostic'], {'code': code, 'help': hint})
            self.assertEqual(len(reply['topics']), 1)
            self.assertIn(code, reply['topics'][0]['codes'])
            self.assertEqual(reply['topics'][0]['example'], render([code, '--example']))
        self.assertIn('workspace', render(['--search', 'ПАМЯТЬ']))
        terms = json.loads(render(['--search', 'NaN', 'fp', '--json']))['topics']
        self.assertIn('floating', [t['name'] for t in terms])
        self.assertIn('sumsq', render(['--require-sumsq']))
        for query in (
            ['--example'],
            ['--list', '--example'],
            ['--search'],
            ['--search', ' '],
            ['--search', 'no_such_keyword_417'],
            ['../../README.md'],
            ['E00'],
            ['--json', '--json'],
            ['floating', '--example', '--json'],
        ):
            with self.assertRaises(ValueError):
                render(query)

    def test_loans_include_effectful_read_and_a_complete_caller(self):
        source = render(['loan', '--example'])
        module, _ = compile_with_proofs(source)
        self.assertIn('return read_sample(&s);', source)
        self.assertEqual(run(module, 'get', [dict(value=71)])['result'], 71)
        for i in (0, 1):
            position = source.index('uses [read(s)]', source.index('proc get') if i else 0)
            wrong = source[:position] + source[position:].replace('uses [read(s)]', 'uses []', 1)
            with self.assertRaisesRegex(AidError, 'E21'):
                compile_with_proofs(wrong)

    def test_model_and_interval_navigation(self):
        for key, name in (
            ('in', 'intervals'),
            ('!in', 'intervals'),
            ('--policy', 'model'),
            ('--from-session', 'sessions'),
            ('--session', 'sessions'),
            ('--where', 'cases'),
            ('--from-trace', 'cases'),
        ):
            self.assertEqual(render([key]), render([name]))
        m, _ = compile_with_proofs(render(['in', '--example']))
        for n in range(6):
            r = run(m, 'ticket', [n, [10, 20, 30, 40]])
            self.assertEqual(r['result'], n * 10 if 1 <= n <= 4 else 0)
        m, _ = compile_with_proofs(render(['sessions', '--example']))
        for n, op, rc, value in [(0, 0, 0, 0), (3, 7, 0, 4), (4, 7, 1, 4)]:
            row = run(m, 'change', [dict(count=n), op])
            self.assertEqual(row['result'], rc)
            self.assertEqual(run(m, 'observe', [row['objects']['s']])['result'], value)

    def test_journal_commands_are_a_reproducible_pair(self):
        body = json.loads(render(['sessions', '--json']))['topics'][0]['text']
        commands = [shlex.split(line) for line in body.splitlines() if line.startswith('  aid ')]
        self.assertEqual([cmd[:2] for cmd in commands], [['aid', 'model'], ['aid', 'cases']])
        with tempfile.TemporaryDirectory() as work:
            for status, command in enumerate(commands):
                args = [str(ROOT / a) if a.startswith('examples/') else a for a in command]
                p = subprocess.run(
                    [sys.executable, '-B', ROOT / args[0], *args[1:]],
                    cwd=work,
                    capture_output=True,
                    timeout=60,
                )
                self.assertEqual(p.returncode, status, p.stderr)
                self.assertFalse(p.stderr)
                report = json.loads(p.stdout)
                if status:
                    self.assertEqual((report['checked'], report['session']['steps']), (3, 4))
                    self.assertEqual(report['difference']['path'], ['objects', 's', 'head'])
                else:
                    self.assertEqual((report['status'], report['can_stop']), ('executed', True))

    def test_cli_examples_and_stdin_work_outside_checkout(self):
        with tempfile.TemporaryDirectory() as work:
            for cli in ([sys.executable, '-B', ROOT / 'aid'], [sys.executable, '-B', ROOT / 'aidc.py']):

                def invoke(*args, source=b'', code=0):
                    result = subprocess.run(
                        [*cli, *args], input=source, capture_output=True, timeout=30, cwd=work
                    )
                    self.assertEqual(result.returncode, code, result.stderr)
                    if code:
                        self.assertFalse(result.stdout)
                        self.assertTrue(result.stderr)
                    else:
                        self.assertFalse(result.stderr)
                    return result

                src = invoke('guide', 'E24', '--example').stdout
                self.assertIn(b'OK', invoke('check', '-', source=src).stdout)
                summary = json.loads(invoke('prove', '-', source=src).stdout)
                self.assertEqual(summary[0]['conditions'], 5)
                broken = src.replace(b'i < 4 else', b'i <= 4 else')
                self.assertIn(b'E24', invoke('check', '-', source=broken, code=1).stderr)
                invoke('check', '-', source=b'\xff', code=1)
                invoke('guide', './private-file', code=2)
                self.assertEqual(list(Path(work).iterdir()), [])
