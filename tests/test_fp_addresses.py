"""Share proof addresses while preserving every memory version and the entire FP domain."""

import re
import unittest

from check import compile_source, compile_with_proofs
from model import run
from postcheck import group_claims
from syntax import AidError
import solver_bridge as solver

FORMULA = """all j in 0..8 limit 8 {
    y[base+j]==old(y[base+j])+weight*x[j]
    || (is_nan(y[base+j]) && is_nan(old(y[base+j])+weight*x[j]))
}"""
PARAMS = '(x:loan buffer<Real,8>,y:edit buffer<Real,16>,base:u32,weight:Real)->u32 uses[fp, read(x),read(y),write(y)]'
KERNEL = f"""internal proc band{PARAMS}
    requires [base<=8]
    ensures [result==0, {FORMULA}] {{
        for i in 0..8 invariant [i<=8, {FORMULA.replace('8 limit 8', 'i')}] {{
            let where = base+i;
            y[where] = y[where]+weight*x[i];
        }}
        return 0;
    }}"""
WRAP = f"""proc call_band{PARAMS}
    ensures [base>8=>result==1&&unwritten(y), base<=8=>result==0,
             result==0=>{FORMULA}] {{
        guard base<=8 else return 1;
        return band(&x,&mut y,base,weight);
    }}"""
TWO_SCALES = """proc scale(x:loan buffer<Real,4>,y:edit buffer<Real,8>,a:Real,b:Real)->u32
    uses[fp, read(x),read(y),write(y)]
    ensures [result==0] {
    for i in 0..4 invariant [i<=4] {y[i]=a*x[i];}
    for j in 0..4 invariant [j<=4,
        all k in 0..j {
            y[4+k]==b*x[k] || (is_nan(y[4+k]) && is_nan(b*x[k]))
        }
    ] {
        let at=4+j;
        y[at]=b*x[j];
    }
    return 0;
}"""
RECORD = """record Factors {scale:Real; stop:u32;}
workspace Block {x:loan buffer<Real,3>;y:buffer<Real,4>;}
proc apply(f:loan Factors,w:edit Block)->u32 uses[fp,read(f),read(w),write(w)]
    ensures [result==1 => f.stop==1 && unwritten(w),
             result==0 => all k in 0..3 limit 3 {
                w.y[k+1]==f.scale*w.x[k] || (is_nan(w.y[k+1]) && is_nan(f.scale*w.x[k]))
             }] {
    if f.stop==1 { return 1; }
    for i in 0..3 invariant [i<=3,
        all j in 0..i {
            w.y[j+1]==f.scale*w.x[j] || (is_nan(w.y[j+1]) && is_nan(f.scale*w.x[j]))
        }
    ] {
        let at=i+1;
        w.y[at]=f.scale*w.x[i];
    }
    return 0;
}"""


def source(width):
    return f'use f{width} as Real;\n' + KERNEL + '\n' + WRAP


def cases():
    for w in (32, 64):
        src = source(w)
        yield src, 'OK'
        yield src.replace('weight*x[i];', 'weight+x[i];'), 'E88'
        yield (
            src.replace(
                'return band(&x,&mut y,base,weight);',
                'let status=band(&x,&mut y,base,weight); y[base]=0.0; return status;',
            ),
            'E72',
        )
        scales = f'use f{w} as Real;\n' + TWO_SCALES
        yield scales, 'OK'
        yield scales.replace('y[at]=b*', 'y[at]=a*'), 'E88'
        yield scales.replace('y[at]=b*', 'y[j]=b*'), 'E88'
        grouped = f'use f{w} as Real;\n' + RECORD
        yield grouped, 'OK'
        yield grouped.replace('if f.stop==1', 'if f.stop!=1'), 'E72'


class AddressProofs(unittest.TestCase):
    def test_equal_subscripts_do_not_need_new_smt_inputs(self):
        for w in (32, 64):
            text = source(w)
            module, proofs = compile_with_proofs(text)
            self.assertEqual(len(proofs), 2)
            for proof in proofs:
                data = proof.query
                expressions = re.findall(
                    r'^\(define-fun \w+ \(\) \(_ BitVec 32\) \(bvadd p2 ordinal\)\)$', data, re.M
                )
                self.assertEqual(len(expressions), 1)
                self.assertIn(solver.FP_POINT_CHECK, data)
                self.assertIn('; aid: scoped premises', data)
                self.assertEqual(data.count('(=> premises '), proof.conditions)
                self.assertIn('(ite (= ((_ extract 0 0) addr_buf', data)
            self.assertNotIn('ordinal', module.ir)
            x = [2, 4, 8, -2, 0, 0.5, -1, 1]
            y = [0.25] * 16
            output = run(module, 'call_band', [x, y, 8, 0.5])
            self.assertEqual(output['objects']['y'], y[:8] + [0.25 + v * 0.5 for v in x])

    def check_split(self, proof):
        data = proof.query.split('(push 1)')[0]
        # Check the generated split as a separate goal, independent of all
        # other equations and hypotheses. Input addresses are arbitrary here.
        (split,) = [l for l in data.splitlines() if l.startswith('(assert (or ') and 'addr_buf' in l]
        names = set(re.findall(r'\b(?:[tp]\d+|m\d+_\d+|(?:addr_)?c?buf\d+|ordinal)\b', split))
        base = ['(set-logic QF_BV)', f'(set-option :timeout {solver.TIMEOUT_MS})']
        for k in sorted(names):
            base.append(f'(declare-const {k} (_ BitVec {64 if k.startswith("addr_") else 32}))')
        pred = split[len('(assert ') : -1]
        base.append(f'(define-fun claim0 () Bool {pred})')
        text = '\n'.join(base) + '\n'
        self.assertIsNone(solver.solve(text, 1, ['ordinal']))
        text += split + '\n(define-fun claim1 () Bool (not (= ordinal (_ bv12 32))))\n'
        index, model = solver.solve(text, 2, ['ordinal'])
        self.assertEqual((index, model), (1, {'ordinal': 12}))

    def test_alternating_assignment_is_only_a_search_hint(self):
        self.check_split(compile_with_proofs(source(32))[1][0])

    def test_record_field_in_hint_does_not_authorize_an_early_stop(self):
        for w in (32, 64):
            text = f'use f{w} as Real;\n' + RECORD
            module, (proof,) = compile_with_proofs(text)
            self.assertIn('(= m0_0 (_ bv', proof.query)
            if w == 32:
                self.check_split(proof)
            block = {'x': [1, 2, 3], 'y': [1, 0, 0, 0]}
            factors = {'scale': 2, 'stop': 0}
            actual = run(module, 'apply', [factors, block])['objects']
            self.assertEqual(actual['w']['y'], [1, 2, 4, 6])
            with self.assertRaises(AidError) as err, group_claims(8):
                compile_source(text.replace('if f.stop==1', 'if f.stop!=1'))
            self.assertEqual(err.exception.code, 'E72')
            self.assertNotEqual(err.exception.counterexample['inputs']['f.stop'], '1')

    def test_later_step_preserves_the_complement_and_separates_coefficients(self):
        for w in (32, 64):
            text = f'use f{w} as Real;\n' + TWO_SCALES
            module, (proof,) = compile_with_proofs(text)
            self.assertIn('(= ordinal (_ bv1 32))', proof.query)
            if w == 32:
                self.check_split(proof)
            output = run(module, 'scale', [[1, 2, 3, 4], [0] * 8, 2, 3])
            self.assertEqual(output['objects']['y'], [2, 4, 6, 8, 3, 6, 9, 12])
            with self.assertRaises(AidError) as err:
                compile_source(text.replace('y[at]=b*', 'y[at]=a*'))
            self.assertEqual(err.exception.code, 'E88')
            ce = err.exception.counterexample
            self.assertEqual(ce['family']['index'], int(ce['iteration']))
            self.assertNotEqual(ce['inputs']['a'], ce['inputs']['b'])

    def test_stale_value_rejected_after_call(self):
        src = source(32).replace(
            'return band(&x,&mut y,base,weight);',
            'let status=band(&x,&mut y,base,weight); y[base]=0.0; return status;',
        )
        with self.assertRaises(AidError) as err, group_claims(8):
            compile_source(src)
        self.assertEqual(err.exception.code, 'E72')
        ce = err.exception.counterexample
        self.assertEqual((ce['condition'], ce['family']['index']), (3, 0))
