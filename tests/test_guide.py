"""The offline manual must not promise examples rejected by the compiler."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from aidguide import catalog, render
from check import compile_with_proofs
from diagnostics import HELP
from sumsq import require_sumsq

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
