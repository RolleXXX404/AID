"""Definedness and proof strategy for nonliteral products in contracts."""

from unittest import TestCase
from unittest.mock import patch

from check import compile_source, compile_with_proofs
from model import run
from syntax import AidError
import solver_bridge


def differential_gain(*, split=False, wrong=False, contract=True):
    """Fixed-point sensor difference with saturating output and a tunable offset."""
    a = '((offset & 511) + (((signal_a & 1023) * (gain & 4095)) >> 10))'
    b = '(((signal_b & 1023) * (gain & 4095)) >> 10)'
    cases = (
        'result <= 255',
        f'({a} <= {b} => result == 0)',
        f'({a} > {b} && {a} - {b} < 255 => result == {a} - {b})',
        f'({a} > {b} && {a} - {b} >= 255 => result == 255)',
    )
    requirements = 'ensures [' + (', ' if split else ' && ').join(cases) + ']' if contract else ''
    return f"""
        fn saturate(a:u32,b:u32)->u32
            ensures [result<=255, a<=b => result==0,
                     a>b && a-b<255 => result==a-b,
                     a>b && a-b>=255 => result==255] {{
            guard a>b else return 0;
            let delta = a -% b;
            if delta < 255 {{return delta;}}
            return 255;
        }}
        proc meter(signal_a:u32,signal_b:u32,gain:u32,offset:u32)->u32 uses[] {requirements} {{
            let factor = gain & 4095;
            let first = ((signal_a & 1023) * factor) >> 10;
            let second = ((signal_b & 1023) * factor) >> 10;
            return saturate(first + (offset & {510 if wrong else 511}),second);
        }}"""


def word_chain(width, *, guards=False, skip=False):
    check = 'guard data[i]==0 else return 1;' if guards else 'reserved |= data[i];'
    return f"""proc scan(data:loan view<u{width},32>)->u32 uses[read(data)]
    ensures [result==0 => data[0]==0 && data[30]==0] {{
        let mut reserved:u{width}=0;
        for i in 0..{30 if skip else 31} {{{check}}}
        guard reserved==0 else return 1;
        let mut state:u{width}=17;
        for i in 0..31 {{state=(state +% data[i]) *% 259;}}
        guard data[31]==state else return 2;
        return 0;
    }}"""


def conditional_store(width, *, premature=False):
    return f"""proc update(data:edit view<u{width},32>,mode:u{width})->u32 uses[read(data),write(data)]
    ensures [result!=0 => data[31]==old(data[31])] {{
        {'store data[31]=mode;' if premature else ''}
        guard mode==1 else return 1;
        let mut state:u{width}=3;
        for i in 0..31 {{state=(state ^ data[i]) *% 259;}}
        store data[31]=state;
        return 0;
    }}"""


def product_cases():
    for width in (32, 64):
        for bad in (False, True):
            status = 'E72' if bad else 'OK'
            yield conditional_store(width, premature=bad), status
            for guards in (False, True):
                yield word_chain(width, guards=guards, skip=bad), status
    for split in (False, True):
        for wrong in (False, True):
            yield differential_gain(split=split, wrong=wrong), 'E72' if wrong else 'OK'
    for width in (32, 64):
        for clause, status in (
            ('result == x * y', 'E72'),
            ('result == x *% y', 'OK'),
            ('x == 0 => result == x * y', 'OK'),
            ('x != 0 || result == x * y', 'OK'),
            ('x == 0 && result == x * y => result == 0', 'OK'),
            ('x * y == 0 => result == 0', 'E72'),
            ('result == (x & 255) * (y & 255)', 'E72'),
        ):
            yield (
                f'proc f(x:u{width},y:u{width})->u{width} uses[] ensures [{clause}]{{return x *% y;}}',
                status,
            )
        helper = f'fn small(x:u{width},y:u{width})->u{width} requires [x*y<100]=x*%y;'
        yield helper + f'proc f()->u{width} uses[]{{return small(1,2);}}', 'OK'
        yield helper + f'proc f()->u{width} uses[]{{return small(5,20);}}', 'E76'
        yield helper.replace('x*y<100', 'x*y<0'), 'E75'
        yield helper + f'proc f()->u{width} uses[]{{return small({2**width - 1},2);}}', 'E76'


class ProductTests(TestCase):
    def test_serial_and_parallel_depth(self):
        serial = parallel = ''
        for i in range(16):
            self.assertEqual(solver_bridge.check_command(serial), '(check-sat)')
            header = f'(define-fun y{i + 1} () (_ BitVec 32)'
            serial += f'{header} (bvmul y{i} y{i}))\n'
            parallel += f'{header} (bvmul y0 y0))\n'
        self.assertEqual(solver_bridge.check_command(serial), solver_bridge.CHAIN_CHECK)
        self.assertEqual(solver_bridge.check_command(parallel), '(check-sat)')
        self.assertEqual(
            solver_bridge.check_command(serial + '; aid: symbolic product\n'), solver_bridge.PRODUCT_CHECK
        )

    def test_serial_product_preserves_concrete_witnesses(self):
        from mutation_model import arguments
        from test_history import without_contracts

        for width in (32, 64):
            for good, bad in (
                (word_chain(width), word_chain(width, skip=True)),
                (word_chain(width, guards=True), word_chain(width, guards=True, skip=True)),
                (conditional_store(width), conditional_store(width, premature=True)),
            ):
                checked, (proof,) = compile_with_proofs(good)
                self.assertIn(solver_bridge.CHAIN_CHECK, proof.query)
                self.assertIn('(set-option :timeout 5000)', proof.query)
                self.assertEqual(checked.ir, compile_source(without_contracts(good)).ir)
                with self.assertRaises(AidError) as failed:
                    compile_source(bad)
                self.assertEqual(failed.exception.code, 'E72')
                witness = failed.exception.counterexample
                self.assertEqual(witness['cause'], 'false')
                module = compile_source(without_contracts(bad))
                (name,) = module.exports
                args = arguments(module.procs[name], witness['inputs'], {})
                outcome = run(module, name, args)
                self.assertEqual(outcome['result'], int(witness['result']))
                if name == 'scan':
                    self.assertEqual(outcome['result'], 0)
                    self.assertNotEqual(args[0][30], 0)
                else:
                    self.assertNotEqual(outcome['result'], 0)
                    self.assertNotEqual(outcome['objects']['data'][31], args[0][31])

    def test_fixed_point_has_the_same_executable_and_a_real_negative_control(self):
        for split in (False, True):
            m, (helper, proof) = compile_with_proofs(differential_gain(split=split))
            self.assertEqual(m.ir, compile_source(differential_gain(contract=False)).ir)
            self.assertNotIn('symbolic product', helper.query)
            self.assertEqual(proof.query.count('; aid: symbolic product\n'), 1)
            self.assertEqual(proof.query.count(solver_bridge.PRODUCT_CHECK), 4 if split else 1)
            self.assertIn('(set-option :timeout 5000)', proof.query)
            self.assertIn('(_ zero_extend 32)', proof.query)
            with self.assertRaises(AidError) as failed:
                compile_source(differential_gain(split=split, wrong=True))
            self.assertEqual(failed.exception.code, 'E72')
            witness = failed.exception.counterexample
            self.assertEqual(witness['cause'], 'false')
            args = [int(witness['inputs'][key]) for key in ('signal_a', 'signal_b', 'gain', 'offset')]
            wrong = compile_source(differential_gain(wrong=True, contract=False))
            self.assertNotEqual(run(m, 'meter', args)['result'], run(wrong, 'meter', args)['result'])

    def test_overflow_is_undefined_at_full_width(self):
        for width in (32, 64):
            text = f'proc f(x:u{width},y:u{width})->u{width} uses[] ensures [result == x * y]{{return x *% y;}}'
            with self.assertRaises(AidError) as failed:
                compile_source(text)
            self.assertEqual(failed.exception.code, 'E72')
            example = failed.exception.counterexample
            self.assertEqual(example['cause'], 'undefined')
            self.assertGreaterEqual(int(example['inputs']['x']) * int(example['inputs']['y']), 2**width)

    def test_no_tactic_change_for_literal_or_wrapping_multiply(self):
        for term in ('x * 3', '3 * x', 'x * C', 'C * x', 'x *% x'):
            source = f'const C:u32=3;proc f(x:u32)->u32 uses[] ensures [x==0 => {term}==0]{{return x;}}'
            _, (proof,) = compile_with_proofs(source)
            self.assertNotIn('symbolic product', proof.query)
            self.assertEqual(proof.query.count('(check-sat)'), 1)

    def test_entry_sat_and_infeasible_are_distinct(self):
        helper = 'fn small(x:u32,y:u32)->u32 requires [x*y<100]=x*%y;'
        _, (proof,) = compile_with_proofs(helper)
        self.assertEqual(proof.query.count(solver_bridge.PRODUCT_CHECK), 2)
        self.assertTrue(proof.summary()['entry_sat'])
        with self.assertRaises(AidError) as failed:
            compile_source(helper.replace('x*y<100', 'x*y<0'))
        self.assertEqual(failed.exception.code, 'E75')
        with self.assertRaises(AidError) as failed:
            compile_source(helper + 'proc g()->u32 uses[]{return small(0xffffffff,2);}')
        self.assertEqual(failed.exception.code, 'E76')
        self.assertEqual(failed.exception.counterexample['cause'], 'undefined')

    def test_unknown_still_blocks_emission_without_a_second_attempt(self):
        source = 'proc f(x:u32,y:u32)->u32 uses[] ensures [x==0 => x*y==0]{return x;}'
        with patch('solver_bridge.solve', side_effect=solver_bridge.SolverError('unknown')) as solve:
            with self.assertRaises(AidError) as failed:
                compile_source(source)
        self.assertEqual(failed.exception.code, 'E74')
        self.assertEqual(solve.call_count, 1)
        self.assertEqual(solver_bridge.check_command(solve.call_args.args[0]), solver_bridge.PRODUCT_CHECK)
