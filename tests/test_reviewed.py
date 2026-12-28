"""Reviewed builds bind the exact source, interface, IR and ELF artifacts."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from bundle import build, generate, match_review, review_fingerprint
from check import compile_source
from verification.listings import sources

ROOT = Path(__file__).resolve().parents[1]
QUEUE = (ROOT / 'examples/queue.aid').read_text(encoding='utf-8')


class ReviewTests(unittest.TestCase):
    def test_all_reviews_are_accounted_for(self):
        registry = json.loads((ROOT / 'reviewed-builds.json').read_text())
        self.assertEqual(set(registry['targets']), {'aarch64', 'riscv64', 'x86_64'})
        for target, table in registry['targets'].items():
            self.assertEqual(set(table), {stem for stem, _ in sources()})
            for name, source in sources():
                with self.subTest(target=target, name=name):
                    files, info = generate(compile_source(source, target), source.encode(),
                                           2, False, reviewed=True)
                    self.assertTrue(info['require_closed'])
                    self.assertEqual(info['undefined_symbols'], [])
                    self.assertEqual(info['review']['module'], name)
                    self.assertEqual(info['review']['sha256'], review_fingerprint(info))
                    self.assertEqual(info['review']['sha256'], table[name])
                    self.assertEqual(info['review'], json.loads(files['report.json'])['review'])

    def test_even_a_comment_changes_the_review_without_changing_machine_code(self):
        changed = '// a new edition\n' + QUEUE
        module = compile_source(changed)
        base = compile_source(QUEUE)
        self.assertEqual(module.ir, base.ir)
        with self.assertRaisesRegex(ValueError, 'no unique reviewed'):
            generate(module, changed.encode(), 2, False, reviewed=True)
        with self.assertRaisesRegex(ValueError, 'no unique reviewed'):
            generate(base, changed.encode(), 2, True, reviewed=True)

    def test_drift_in_each_artifact_and_in_audit_is_rejected(self):
        files, info = generate(compile_source(QUEUE), QUEUE.encode(), 2, True)
        for key in info['files']:
            mutated = deepcopy(info)
            mutated['files'][key]['sha256'] = sha256(b'modified').hexdigest()
            with self.subTest(name=key), self.assertRaisesRegex(ValueError, 'no unique reviewed'):
                match_review(mutated, files)
        with self.assertRaisesRegex(ValueError, 'listing'):
            match_review(info, {**files, 'module.s': b'changed'})
        for changed in [dict(undefined_symbols=['helper']), dict(require_closed=False)]:
            with self.assertRaisesRegex(ValueError, 'requires definitions'):
                match_review({**info, **changed}, files)

    def test_flags_and_mutation_do_not_leave_a_bundle(self):
        ipc = (ROOT / 'examples/ipc.aid').read_text(encoding='utf-8')
        for target, opt in [('wasm32', 2), ('aarch64', 1)]:
            with self.assertRaisesRegex(ValueError, 'O2'):
                generate(compile_source(ipc, target), ipc.encode(), opt, False, reviewed=True)
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / 'bad'
            with patch('bundle.imports', return_value='U bad_helper'):
                with self.assertRaisesRegex(ValueError, 'unresolved'):
                    build(compile_source(QUEUE), QUEUE.encode(), output, 2, False, reviewed=True)
            self.assertFalse(output.exists())
            with self.assertRaisesRegex(ValueError, 'known code'):
                build(compile_source(QUEUE, fuse_guards=False), QUEUE.encode(), output,
                      2, False, reviewed=True)
            self.assertFalse(output.exists())

    def test_rejected_object_cannot_replace_previous_file(self):
        with tempfile.TemporaryDirectory() as work:
            target = Path(work) / 'current.o'
            target.write_bytes(b'old')
            src = Path(work) / 'new.aid'
            src.write_text(QUEUE.replace('256', '128'), encoding='utf-8')
            cmd = [sys.executable, '-B', ROOT / 'aidc.py', 'obj', src, '--reviewed', '-o', target]
            p = subprocess.run(cmd, check=False, capture_output=True, timeout=30)
            self.assertEqual(p.returncode, 1)
            self.assertIn(b'known code', p.stderr)
            self.assertEqual(target.read_bytes(), b'old')
