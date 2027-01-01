"""Lazy return-code filtering retains coverage, definedness and repeated-status writes."""

from pathlib import Path
import unittest
from unittest.mock import patch

from check import compile_source, compile_with_proofs
from model import run
from mutation_model import arguments, confirm_violation
from postcheck import group_claims
import solver_bridge
from syntax import AidError

EXAMPLE = Path(__file__).resolve().parents[1] / 'examples/arithmetic/inverse.aid'


def quotients(ty):
    correct = EXAMPLE.read_text('ascii').replace('double', ty)
    site = 'dst.value = 1.0 / x;'
    assert correct.count(site) == 1
    for expr in ('1.0 / 2.0', 'x / 1.0', '1.0 / 0.25'):
        yield correct.replace(site, f'dst.value = {expr};')
    # Only x=1 can violate this formula. Neither fixed input pattern finds it.
    yield correct.replace(site, 'if x==1.0 {dst.value=1.0/2.0; return Status.Ok;}\n    ' + site)


def cases():
    for ty in ('f32', 'f64'):
        cell = 'out[0]'
        old = 'old(out[0])'
        keep = f'({cell}=={old} || (is_nan({cell}) && is_nan({old})))'
        start = f'proc f(mode:u32,x:{ty},out:edit view<{ty},1>)->u32 uses[fp,read(out),write(out)]'
        clean = 'if mode==0{return 1;} if mode==1{return 2;}out[0]=x*x;return 0;'
        for pred in (
            f'result!=0 => {keep}',
            f'0!=result => {keep}',
            f'result==0 || {keep}',
            f'!(result!=0 && !{keep})',
            f'result!=0 => (result==1 => {keep})',
        ):
            program = start + f'ensures[{pred}]' + '{' + clean + '}'
            yield program, 'OK'
            yield program.replace('return 1;', 'out[0]=x;return 1;'), 'E72'
        contract = start + f'ensures [result==1 => {keep}]'
        for body, expected in (
            ('if mode==0{return 1;} out[0]=x;return 1;', 'E72'),
            ('if mode==0{return 1;} out[0]=x;return mode;', 'E72'),
            ('if mode==0{out[0]=x;} return 1;', 'E72'),
            ('if mode==0{return 1;} out[0]=x;return 0;', 'OK'),
            ('if mode==0{out[0]=x;return 0;} return mode;', 'OK'),
        ):
            yield contract + '{' + body + '}', expected
        yield start + 'ensures[result!=0 => out[0]==old(out[0])]{' + clean + '}', 'E72'
        yield (
            start
            + 'ensures[result==0 => out[0]==0.0, out[0]==0.0]{if mode==1{return 1;}out[0]=0.0;return 0;}',
            'E72',
        )
        yield (
            start
            + 'ensures[result==0 => out[0]==0.0, result==1 => out[0]==1.0]{if mode==1{out[0]=1.0;return 1;}out[0]=0.0;return 0;}',
            'OK',
        )
        yield start + 'ensures[result==8 => out[1]==0.0]{' + clean + '}', 'E24'
        # No integer comparison rule may be applied to floating results. Both
        # zeros compare equal and NaN compares unequal even to itself.
        yield (
            start.replace('->u32', '->' + ty)
            + f'ensures[result==0.0 => {keep}]'
            + '{if mode==0{return 0.0;}out[0]=x;return -0.0;}',
            'E72',
        )
        for sign in ('int', 'long'):
            header = start.replace('->u32', '->' + sign)
            for status in ('-1', '1'):
                base = (
                    header
                    + f'ensures [{status}==result => {keep}]'
                    + '{if mode==0{return '
                    + status
                    + ';}out[0]=x;return 0;}'
                )
                yield base, 'OK'
                yield base.replace('return 0;', 'return ' + status + ';'), 'E72'
        prefix = f'proc g(a:{ty},b:{ty})->u32 uses[fp] ensures['
        nan = '(is_nan(a)||is_nan(b)||(is_zero(a)&&is_zero(b))||(is_inf(a)&&is_inf(b)))'
        for op, cond in (('==', '!' + nan), ('!=', nan)):
            relation = f'((a/b){op}(a/b))'
            yield prefix + f'{relation} => {cond}, {cond} => {relation}' + ']{return 0;}', 'OK'
            # With first-class bool, both predicates have the same type.
            # Verify equivalence, reject its inverse, and still reject 1 as a bool.
            yield prefix + f'{relation} == ({cond})' + ']{return 0;}', 'OK'
            yield prefix + f'{relation} != ({cond})' + ']{return 0;}', 'E72'
            yield prefix + f'{relation} == 1' + ']{return 0;}', 'E71'
        yield prefix + '(a/b)==(a/b)]{return 0;}', 'E72'
        yield prefix + '(1.0/2.0)==(2.0/1.0)]{return 0;}', 'E72'
        yield prefix + '(0.0/0.0)!=(0.0/0.0)]{return 0;}', 'OK'
        yield prefix + '(1.0/0.0)==(1.0/0.0)]{return 0;}', 'OK'
        yield prefix + '(a/b)==(a/b) || ' + nan + ']{return 0;}', 'OK'
        yield prefix + '(a/b)!=(a/b) || !' + nan + ']{return 0;}', 'OK'
    program = EXAMPLE.read_text('ascii')
    yield program, 'OK'
    yield program.replace('return Status.Bad;', '{dst.value = 1.0; return Status.Bad;}'), 'E72'
    for ty in ('double', 'float'):
        for mutant in quotients(ty):
            yield mutant, 'E72'


class ExitTests(unittest.TestCase):
    def test_different_quotients_and_single_failing_denominator(self):
        for ty in ('float', 'double'):
            correct = EXAMPLE.read_text('ascii').replace('double', ty)
            self.assertNotIn('; aid: scalar quotients', compile_with_proofs(correct)[1][0].query)
            for size in (1, 8):
                for i, text in enumerate(quotients(ty)):
                    with self.subTest(ty=ty, group=size, edit=i), group_claims(size):
                        with self.assertRaises(AidError) as err:
                            compile_source(text)
                        self.assertEqual(err.exception.code, 'E72')
                        example = err.exception.counterexample
                        self.assertEqual((example['cause'], example['condition']), ('false', 1))
                        body = compile_source(text[: text.index('ensures')] + '{' + text.split('] {', 1)[1])
                        args = arguments(body.procs['inverse'], example['inputs'], {})
                        if i == 3:
                            self.assertEqual(
                                args[0], '0x3f800000' if ty == 'float' else '0x3ff0000000000000'
                            )
                        self.assertEqual(
                            confirm_violation(text, body, 'inverse', err.exception, args)['logic'],
                            'QF_FPBV',
                        )

    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(source=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_failure_written_then_replayed(self):
        source = EXAMPLE.read_text('ascii').replace(
            'return Status.Bad;', '{dst.value = 1.0; return Status.Bad;}'
        )
        m = compile_source(source[: source.index('ensures')] + '{' + source.split('] {', 1)[1])
        for group in (1, 8):
            with group_claims(group), self.assertRaises(AidError) as caught:
                compile_source(source)
            error = caught.exception
            self.assertEqual(error.code, 'E72')
            args = arguments(m.procs['inverse'], error.counterexample['inputs'], {})
            self.assertEqual(run(m, 'inverse', args)['result'], 1)
            self.assertEqual(confirm_violation(source, m, 'inverse', error, args)['logic'], 'QF_FPBV')

    def test_numerical_contract_is_erased_and_unknown_blocks(self):
        source = EXAMPLE.read_text('ascii')
        raw = compile_source(source[: source.index('ensures')] + '{' + source.split('] {', 1)[1]).ir
        for group in (1, 8):
            with group_claims(group):
                m, (proof,) = compile_with_proofs(source)
                self.assertEqual(m.ir, raw)
                self.assertEqual(proof.query.count('(check-sat'), 1 if group == 8 else proof.conditions)
                self.assertIn('coverage', proof.query)
                entry = 'solver_bridge.solve' if group == 1 else 'solver_bridge.solve_grouped'
                with patch(entry, side_effect=solver_bridge.Unknown(0, 'budget')):
                    with self.assertRaises(AidError) as caught:
                        compile_source(source)
                    self.assertEqual(caught.exception.code, 'E74')
