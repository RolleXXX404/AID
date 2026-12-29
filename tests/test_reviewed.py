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
    def test_retry_family_and_enumerated_claims_require_distinct_approvals(self):
        examples = dict(sources())
        old, new = examples['retry'], examples['retry_all']
        self.assertEqual(new, (ROOT / 'examples/systems/retry.aid').read_text('ascii'))
        self.assertEqual(old, (ROOT / 'verification/lab/RetryEnumerated.aid').read_text('ascii'))
        shorter = new.replace('all i in 1..TRIES {', 'all i in 1..TRIES - 1 {')
        self.assertNotEqual(shorter, new)
        first, a = generate(compile_source(old), old.encode(), 2, True, reviewed=True)
        second, b = generate(compile_source(new), new.encode(), 2, True, reviewed=True)
        self.assertEqual((a['review']['module'], b['review']['module']), ('retry', 'retry_all'))
        self.assertNotEqual(a['review']['sha256'], b['review']['sha256'])
        for key in ('raw.ll', 'target.ll', 'module.s', 'module.o', 'proof-attempts.smt2'):
            self.assertEqual(first[key], second[key])
        proof = 'proof-try_offer.smt2'
        self.assertNotEqual(first[proof], second[proof])
        with self.assertRaisesRegex(ValueError, 'proof-try_offer'):
            match_review(b, {**second, proof: first[proof]})
        candidate = compile_source(shorter)
        self.assertEqual(candidate.ir, second['raw.ll'].decode())
        with self.assertRaisesRegex(ValueError, 'no unique reviewed'):
            generate(candidate, shorter.encode(), 2, True, reviewed=True)

    def test_contract_weakening_is_not_a_reviewed_build(self):
        source = (ROOT / 'examples/contracts/sq.aid').read_text(encoding='ascii')
        changed = source.replace('q.user_data == tag','q.user_data == q.user_data')
        self.assertNotEqual(changed,source)
        original, weaker = [compile_source(src) for src in (source,changed)]
        self.assertEqual(original.ir,weaker.ir)
        files, approved = generate(original,source.encode(),2,True,reviewed=True)
        self.assertEqual(approved['review']['module'],'sq')
        self.assertEqual(files['module.s'], (ROOT/'verification/asm/notify.aarch64.s').read_bytes())
        self.assertEqual(approved['proofs'][0]['conditions'],7)
        with self.assertRaisesRegex(ValueError,'no unique reviewed'):
            generate(weaker,changed.encode(),2,True,reviewed=True)
        with self.assertRaisesRegex(ValueError,'proof-post_notify.smt2'):
            match_review(approved, {**files,'proof-post_notify.smt2':b'(check-sat)'})
        modified = deepcopy(approved)
        modified['proofs'][0]['conditions']=6
        with self.assertRaisesRegex(ValueError,'no unique reviewed'):
            match_review(modified,files)

    def test_record_stack_measurements_distinguish_incoming_arguments(self):
        for folder,name,stack in [('protocol','dispatch',8),('contracts','fanout',32)]:
            src = (ROOT/'examples'/folder/f'{name}.aid').read_bytes()
            for target in ('aarch64','riscv64','x86_64'):
                files, info = generate(compile_source(src.decode(),target),src,2,True,reviewed=True)
                fn, = info['object']['functions']
                self.assertEqual(fn['stack_frame_bytes'],stack if target=='x86_64' else 0)
                if target=='x86_64':
                    operations = [line.split() for line in files['module.s'].decode().splitlines() if line.strip()]
                    saves = [x[1] for x in operations if x[0]=='pushq']
                    restored = [x[1] for x in operations if x[0]=='popq']
                    self.assertEqual((len(saves)*8,saves[::-1]),(stack,restored))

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
