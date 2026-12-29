"""A diagnostic solver transcript is never a successful proof artifact."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import aidc
from check import compile_with_proofs
from test_unknown import SIX, adapter, cases, check_location


def validate_dump(path, case, proof):
    if path.stat().st_mode & 0o077:
        raise AssertionError('diagnostic readable outside owner')
    data = path.read_text('ascii')
    header, where, program = data.split('\n', 2)
    if header != '; AID UNKNOWN diagnostic only. This file authorizes no build.':
        raise AssertionError(header)
    if (
        where
        != f'; procedure {proof["procedure"]} phase {proof["phase"]} query {proof["query"]} timeout_ms 5000'
    ):
        raise AssertionError(where)
    if not program.startswith('(set-logic QF_BV)\n') or '(set-option :timeout 5000)' not in program:
        raise AssertionError('profile or timeout changed')
    if program.count('(check-sat') != proof['query'] or '(get-value' in program:
        raise AssertionError('wrong number of checks or model request')
    if program.count('(push 1)') != proof.get('claim', 0) or program.count('(push 1)') != program.count(
        '(pop 1)'
    ):
        raise AssertionError('incorrect context')
    for index in range(proof.get('claim', 0)):
        expected = f'(push 1)\n(assert (not claim{index}))\n{case.strategy}\n(pop 1)\n'
        if program.count(expected) != 1:
            raise AssertionError('wrong query or strategy')
    if proof.get('claim') and not program.endswith(expected):
        raise AssertionError('wrong final check')
    return program


class UnknownExportTests(unittest.TestCase):
    def invoke(self, case, *extra, action='obj'):
        self.source.write_text(case.source, encoding='ascii')
        argv = [
            'aidc.py',
            action,
            str(self.source),
            '--diagnostic-format=json',
            '-o',
            str(self.out),
            '--dump-unknown',
            str(self.dump),
            *extra,
        ]
        if case.library:
            library = self.root / 'lib.aid'
            library.write_text(case.library, encoding='ascii')
            argv += ['--module', str(library)]
        stub = adapter(case)
        with (
            patch('solver_bridge.C.CDLL', return_value=stub),
            patch('sys.argv', argv),
            self.assertRaises(SystemExit) as failed,
        ):
            aidc.main()
        self.assertFalse(self.out.exists())
        return json.loads(failed.exception.code), stub

    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.source = self.root / 'source.aid'
        self.out = self.root / 'out'
        self.dump = self.root / 'pending.smt2'

    def test_exact_prefix_no_solver_retry(self):
        for case in cases():
            data, stub = self.invoke(case)
            check_location(case, data, 'timeout')
            program = validate_dump(self.dump, case, data['proof'])
            sent = [c.args[1] for c in stub.Z3_eval_smtlib2_string.call_args_list]
            self.assertEqual(sent[-1], b'(get-info :reason-unknown)')
            self.assertEqual(sent.count(b'(get-info :reason-unknown)'), 1)
            head = next(s for s in reversed(sent) if s.startswith(b'(set-logic'))
            self.assertEqual(program.split('(push 1)')[0].encode('ascii'), head)
            if not case.library:
                _, (ordinary,) = compile_with_proofs(case.source)
                self.assertTrue(ordinary.query.startswith(program))
            self.dump.unlink()

    def test_existing_file_and_symlink_not_overwritten(self):
        case = next(c for c in cases() if c.source == SIX)
        original = self.root / 'saved'
        original.write_bytes(b'keep')
        for linked in (False, True):
            if linked:
                self.dump.symlink_to(original)
            else:
                self.dump.write_bytes(b'keep')
            data, _ = self.invoke(case, action='build')
            check_location(case, data, 'timeout')
            self.assertIn('cannot write UNKNOWN', data['notes'][-1]['message'])
            self.assertEqual(self.dump.read_bytes(), b'keep')
            self.dump.unlink()
        self.assertEqual(original.read_bytes(), b'keep')

    def test_success_and_false_have_no_diagnostic_dump(self):
        argv = ['aidc.py', 'raw', str(self.source), '--dump-unknown', str(self.dump), '-o', str(self.out)]
        for source in (SIX, SIX.replace('result == x', 'result != x', 1)):
            self.source.write_text(source)
            with patch('sys.argv', argv):
                if source == SIX:
                    aidc.main()
                    self.assertTrue(self.out.is_file())
                    self.out.unlink()
                else:
                    with self.assertRaisesRegex(SystemExit, 'E72'):
                        aidc.main()
                    self.assertFalse(self.out.exists())
            self.assertFalse(self.dump.exists())

    def test_multiple_diagnostics_choose_first_unknown_in_source_order(self):
        case = next(c for c in cases() if c.source == SIX)
        from dataclasses import replace

        joined = replace(case, source=case.source + '\n' + case.source.replace('sample', 'other'))
        data, _ = self.invoke(joined, '--keep-going', action='check')
        self.assertEqual([e['proof']['procedure'] for e in data], ['sample', 'other'])
        validate_dump(self.dump, case, data[0]['proof'])
