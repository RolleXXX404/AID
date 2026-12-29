"""Deterministic E74 locations, independent of host speed and solver heuristics."""

from dataclasses import dataclass
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import MagicMock, patch

import aidc
from check import compile_source
from diagnostics import diagnostic
from solver_bridge import BOUNDED_CONTEXT, CHAIN_CHECK, PRODUCT_JOINS
from syntax import AidError
from test_iterations import LAST_BIT, MIN_PRODUCT, shared_selections
from test_products import word_chain

SIX = (
    'proc sample(x:u32)->u32 uses[] ensures [\n'
    + '    result == x,\n' * 5
    + '    result == x\n] {return x;}'
)
ENTRY = """fn gate(x:u32)->u32
    requires [x>0,
              x<9]
    ensures [result==x,
             result<9] = x;"""
COVERAGE = 'fn gate(x:u32)->u32 requires [x>0] = x;'
INDEXED = (
    'proc f(s:signal<u32>)->u32 uses[acquire(s)] ensures [result==observed(s,7)]'
    '{let mut x:u32=0; for i in 0..8 {x=acquire(s);} return x;}'
)
LIB = """module hw {
    pub fn gate(x:u32)->u32
        requires [x>0,
                  x<9]
        ensures [result==x] = x;
}"""
MAIN = """module driver {
    use hw::gate as clip;
    pub proc sample()->u32 uses[]
        ensures [result==1,
                 result!=0] {
        return clip(clip(1));
    }
}"""


@dataclass(frozen=True)
class Case:
    source: str
    line: int
    operator: str
    proof: dict
    reply: str
    library: str = ''
    strategy: str = '(check-sat)'

    @property
    def column(self):
        return self.source.splitlines()[self.line - 1].index(self.operator) + 1


def cases():
    yield Case(
        'proc sample(x:u32)->u32 uses[] ensures [all k in 4..12 { result==x }] {return x;}',
        1,
        '==',
        dict(procedure='sample', phase='ensures', query=6, claim=6, condition=6,
             family=dict(binder='k', index=9)),
        'unsat ' * 5 + 'unknown',
    )
    yield Case(
        MIN_PRODUCT,
        1,
        '<=',
        dict(procedure='floor_word', phase='ensures', query=1, claim=1, condition=1),
        'unknown',
        strategy=PRODUCT_JOINS,
    )
    yield Case(
        LAST_BIT,
        1,
        '<=',
        dict(procedure='top', phase='ensures', query=1, claim=1, condition=1),
        'unknown',
        strategy=BOUNDED_CONTEXT,
    )
    yield Case(
        word_chain(64),
        2,
        '=>',
        dict(procedure='scan', phase='ensures', query=1, claim=1, condition=1),
        'unknown',
        strategy=CHAIN_CHECK,
    )
    yield Case(
        INDEXED,
        1,
        '==',
        dict(procedure='f', phase='ensures', query=1, claim=1, condition=1),
        'unknown',
        strategy='(check-sat-using qfbv)',
    )
    yield Case(
        shared_selections(),
        1,
        '<=',
        dict(procedure='f', phase='ensures', query=1, claim=1, condition=1),
        'unknown',
        strategy=BOUNDED_CONTEXT,
    )
    yield Case(
        SIX,
        7,
        '==',
        dict(procedure='sample', phase='ensures', query=6, claim=6, condition=6),
        'unsat ' * 5 + 'unknown',
    )
    yield Case(ENTRY, 2, '>', dict(procedure='gate', phase='entry', query=1, requirements=2), 'unknown')
    yield Case(
        ENTRY,
        5,
        '<',
        dict(procedure='gate', phase='ensures', query=3, claim=2, condition=2),
        'sat unsat unknown',
    )
    yield Case(
        COVERAGE, 1, 'gate', dict(procedure='gate', phase='coverage', query=2, claim=1), 'sat unknown'
    )
    yield Case(
        MAIN,
        6,
        'clip',
        dict(
            procedure='driver::sample',
            phase='call',
            query=4,
            claim=4,
            condition=2,
            call=2,
            callee='hw::gate',
        ),
        'unsat unsat unsat unknown unsat unsat',
        LIB,
    )
    yield Case(
        MAIN,
        5,
        '!=',
        dict(procedure='driver::sample', phase='ensures', query=6, claim=6, condition=2),
        'unsat ' * 5 + 'unknown',
        LIB,
    )


def check_location(case, data, reason=None):
    if data['code'] != 'E74' or 'counterexample' in data:
        raise AssertionError(data)
    if (data['line'], data['column'], data['end_column']) != (
        case.line,
        case.column,
        case.column + len(case.operator),
    ):
        raise AssertionError(data)
    expected = dict(case.proof, status='unknown', strategy=case.strategy, timeout_ms=5000)
    if reason is not None:
        expected['reason_unknown'] = reason
    if data['proof'] != expected:
        raise AssertionError((expected, data))
    if expected['phase'] == 'call':
        if Path(data['notes'][0]['file']).name != 'lib.aid' or data['notes'][0]['line'] != 4:
            raise AssertionError(data)
    if expected['phase'] == 'entry' and data['notes'][0]['line'] != 3:
        raise AssertionError(data)


def adapter(case, reason=b'(:reason-unknown "timeout")'):
    lib = MagicMock()
    answers = None

    def respond(_context, data):
        nonlocal answers
        if data.startswith(b'(set-logic'):
            preliminary = case.library and b'(define-fun arg2_0 ' not in data
            answers = iter(b'sat unsat'.split() if preliminary else case.reply.encode().split())
            return next(answers) if b'(check-sat' in data else b''
        if data == b'(get-info :reason-unknown)':
            return reason
        if data == b'(pop 1)':
            return b''
        assert b'(assert (not claim' in data, data
        return next(answers)

    lib.Z3_eval_smtlib2_string.side_effect = respond
    return lib


class UnknownTests(unittest.TestCase):
    def test_exact_unproved_item_and_no_object(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            main, lib, out = root / 'main.aid', root / 'lib.aid', root / 'out.o'
            for case in cases():
                main.write_text(case.source, encoding='ascii')
                argv = ['aidc.py', 'obj', str(main), '--diagnostic-format=json', '-o', str(out)]
                if case.library:
                    lib.write_text(case.library, encoding='ascii')
                    argv.extend(['--module', str(lib)])
                stub = adapter(case)
                with (
                    self.subTest(phase=case.proof),
                    patch('solver_bridge.C.CDLL', return_value=stub),
                    patch('aidc.emit') as emit,
                    patch('sys.argv', argv),
                    self.assertRaises(SystemExit) as failed,
                ):
                    aidc.main()
                data = json.loads(failed.exception.code)
                check_location(case, data, 'timeout')
                self.assertEqual(Path(data['file']), main)
                self.assertFalse(out.exists())
                emit.assert_not_called()
                calls = [c.args[1] for c in stub.Z3_eval_smtlib2_string.call_args_list]
                self.assertEqual(calls[-1], b'(get-info :reason-unknown)')
                self.assertEqual(calls.count(b'(get-info :reason-unknown)'), 1)

    def test_missing_reason_never_moves_the_location_or_creates_a_witness(self):
        case = next(c for c in cases() if c.source == SIX)
        for reply in (b'', b'(:reason-unknown "")', b'(error "not supported")'):
            with patch('solver_bridge.C.CDLL', return_value=adapter(case, reply)):
                with self.assertRaises(AidError) as failed:
                    compile_source(case.source)
            error = failed.exception
            check_location(case, json.loads(diagnostic('main.aid', case.source, error, 'json')))
            text = diagnostic('main.aid', case.source, error)
            self.assertIn('postcondition 6', text)
            self.assertIn('budget 5000 ms', text)

    def test_batch_continues_after_unknown_without_producing_an_object(self):
        from incremental import batch

        case = next(c for c in cases() if c.source == SIX)
        lines = [
            json.dumps(text).encode() for text in (case.source, 'proc g(x:u32)->u32 uses[]{return x+1;}')
        ]
        output = io.StringIO()
        with patch('solver_bridge.C.CDLL', return_value=adapter(case)):
            self.assertEqual(batch(lines, output, 'aarch64', 2, False), 1)
        item, following = map(json.loads, output.getvalue().splitlines())
        self.assertNotIn('object_base64', item)
        check_location(case, item['error'], 'timeout')
        self.assertEqual(following['error']['code'], 'E16')
