"""Independent Rust forward scan vs Python index oracle and reverse scan. Requires z3."""

from dataclasses import replace
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from check import compile_source
from mutation_sites import Body, OPERATORS
from objectinfo import require
from semantic_verify import jobs
from syntax import AidError, Token
from verification.research.bounded_all import (
    LIMITS,
    Rule,
    first_bad,
    obligations,
    smt,
    solve,
    specimen,
    word,
)
from verification.research.test_bounded_all import sparse
from test_before import ABA, EARLY, LAZY, NESTED

RUST = ROOT / 'target/release/examples/prefix-proof'
SIGNAL = 'proc f(s:signal<u32>)->u32 uses[acquire(s)]{let a=acquire(s);let b=acquire(s);return acquire(s);}'
EMPTY = 'proc f(s:signal<u32>)->u32 uses[]{return 0;}'


def rust_args(rules):
    return [
        arg
        for r in rules
        for arg in (
            r.signal,
            str(r.ceiling),
            str(r.lo),
            str(r.drop_last).lower(),
            str(r.guarded).lower(),
            r.predicate,
        )
    ]


def rust(source, name, rules, expected_error=False, env=None):
    with tempfile.TemporaryDirectory(prefix='prefix-rust-') as tmp:
        path = Path(tmp) / 'input.aid'
        out = path.with_suffix('.smt2')
        path.write_text(source, encoding='utf-8')
        result = subprocess.run(
            [RUST, '--smt2', out, path, name, *rust_args(rules)], env=env, capture_output=True, timeout=60
        )
        if expected_error:
            require(
                result.returncode in (1, 2) and result.stderr and not result.stdout and not out.exists(),
                f'error was not reported: {result!r}',
            )
            return result
        require(result.returncode in (0, 1) and not result.stderr, f'unexpected result: {result!r}')
        report = json.loads(result.stdout)
        formula = out.read_text(encoding='ascii')
        require(report['status'] == ('rejected' if result.returncode else 'proved'), 'wrong Rust status')
        require(
            report['bytes'] == len(formula) and report['queries'] == formula.count('(check-sat'),
            'bad metrics',
        )
        return report, formula


def namespace(formula, prefix, width):
    """Only for the sparse fixture. Fixed declarations, no hidden assertion on inputs."""
    header = formula.split('(push 1)\n', 1)[0].splitlines()
    require(header[:2] == ['(set-logic QF_BV)', '(set-option :timeout 5000)'], 'unexpected checker options')
    declared = set()
    definitions = []
    mapping = {}
    for line in header[2:]:
        if line.startswith(';'):
            continue
        if line.startswith('(declare-const '):
            declared.add(line)
            continue
        match = re.fullmatch(r'\(define-fun ([a-z0-9_]+) \(\) .+\)', line)
        require(match and match[1] not in mapping, f'unsupported shared-input formula: {line[:100]}')
        mapping[match[1]] = prefix + match[1]
        definitions.append(line)
    expected = {
        '(declare-const p1 (_ BitVec 32))',
        *(f'(declare-const a{k} (_ BitVec {width}))' for k in range(1, 7)),
    }
    require(declared == expected, 'unexpected scalar or acquire inputs')

    def rewrite(text):
        return re.sub(r'\b[a-z0-9_]+\b', lambda m: mapping.get(m[0], m[0]), text)

    return rewrite('\n'.join(definitions)), sorted(expected)


def compare_all_inputs(width, rule, corrupt=False):
    """Search for a counterexample over the same six arbitrary words and all active subsets."""
    source = sparse(width, 6)
    py = obligations(compile_source(source), 'f', [rule], 'indices')
    count = py.history(Token('s', 1, 1)).term
    bad = first_bad(py.prefix_claims[1][2], width)
    eligible = f'(and (bvule {count} {word(rule.ceiling, width)}) (bvugt {count} {word(rule.lo + int(rule.drop_last), width)}))'
    py.define('oracle', width, f'(ite {eligible} {bad} {word(2**32 - 1, width)})')
    rs, formula = rust(source, 'f', [rule])
    left, inputs = namespace(smt(py), 'left_', width)
    right, _ = namespace(formula, 'right_', width)
    same = [
        '(= left_coverage right_coverage #x00000001)',
        '(= left_ret right_ret)',
        'left_claim0',
        'right_claim0',
        '(= left_d1 right_d1)',
        '(= left_claim1 right_claim1)',
        '(= left_oracle right_prefix_bad1)',
    ]
    for i in range(6):
        actual = f'(ite (= ((_ extract {i} {i}) p1) #b1) #x00000001 #x00000000)'
        same.append(f'(= left_live{i + 1} right_live{i + 1} {actual})')
    if corrupt:
        same[-1] = same[-1].replace('right_live6', 'right_live1')
    pair = '\n'.join(
        [
            '(set-logic QF_BV)',
            '(set-option :timeout 5000)',
            *inputs,
            left,
            right,
            '(assert (not (and ' + ' '.join(same) + ')))',
            '(check-sat-using qfbv)',
            '',
        ]
    )
    result = subprocess.run(['z3', '-in', '-smt2'], input=pair, text=True, capture_output=True, timeout=15)
    require(
        not result.returncode and not result.stderr and result.stdout.strip() in ('sat', 'unsat'),
        f'inconclusive comparison: {result.stdout[:300]} {result.stderr[:100]}',
    )
    return result.stdout.strip(), rs['status']


class PrefixParityTests(unittest.TestCase):
    def compare(self, src, rules, status='proved', cause=None, idx=None, number=1):
        m = compile_source(src)
        (proc,) = m.exports
        py = solve(obligations(m, proc, rules, 'suffix'))
        rs, query = rust(src, proc, rules)
        self.assertNotRegex(query, r'\((forall|exists|Array)\b')
        for result in (py, rs):
            self.assertEqual(result['status'], status, result)
            if cause:
                self.assertEqual((result['cause'], result['rule'], result['index']), (cause, number, idx))
        return py, rs

    def test_arbitrary_values_and_reachability(self):
        for width in (32, 64):
            for rule in (
                Rule('s', 6, 'v>6'),
                Rule('s', 6, 'v-1>i', guarded=False),
                Rule('s', 6, 'v==0 || v-1>=i', lo=1),
                Rule('s', 6, 'i<v', drop_last=False),
                Rule('s', 6, 'i>0 && i-2==0'),
                Rule('s', 6, 'v>0 => v-1<v', lo=2),
                Rule('s', 6, 'bits(v,0,2)==0'),
                Rule('s', 6, 'v+%1!=v'),
                Rule('s', 3, 'v-1>i', drop_last=False),
            ):
                with self.subTest(width=width, rule=rule):
                    self.assertEqual(compare_all_inputs(width, rule)[0], 'unsat')
        self.assertEqual(compare_all_inputs(32, Rule('s', 6, 'v>6'), True)[0], 'sat')

    def test_bounded_prefix_and_unchanged_rule(self):
        for n in LIMITS:
            self.compare(specimen(n), [Rule('s', n, 'v>6')])
        src = specimen(4).replace('x>6', 'x>5')
        pair = self.compare(src, [Rule('s', 4, 'v>6')], 'rejected')
        for item in pair:
            idx = item['index']
            self.assertEqual(item['cause'], 'false')
            self.assertLess(idx, len(item['trace']) - 1)
            self.assertEqual(item['trace'][idx]['value'], '6')

    def test_eager_type_check_and_lazy_range(self):
        rule = Rule('s', 3, 'v-1==0')
        self.compare(EMPTY, [rule])
        self.compare(EMPTY, [replace(rule, guarded=False)], 'rejected', 'undefined')
        self.compare(EMPTY, [replace(rule, guarded=False, drop_last=False)])
        self.compare(SIGNAL, [Rule('s', 3, 'v==0 || v-1<v')])
        self.compare(SIGNAL, [Rule('s', 3, 'i<1')], 'rejected', 'false', 1)
        self.compare(SIGNAL, [Rule('s', 3, 'i>0 && i-2==0')], 'rejected', 'false', 0)
        self.compare(SIGNAL, [Rule('s', 3, 'i-2==0', lo=1)], 'rejected', 'undefined', 1)
        self.compare(SIGNAL, [Rule('s', 3, 'i<2', drop_last=False)], 'rejected', 'false', 2)
        self.compare(SIGNAL, [Rule('s', 2, 'v==v')], 'rejected', 'false')
        for wrong in (
            Rule('s', 257, 'v>0'),
            Rule('s', 2, 'v>0', lo=3),
            Rule('s', 1, 'v'),
            Rule('s', 1, 'result==0'),
            Rule('s', 1, 'acquire(s)>0'),
            Rule('s', 1, 'v==0,i==0'),
            Rule('s', 1, 'i==0] {}'),
            Rule('s', 1, 'bits(v,32,1)==1'),
            Rule('absent', 4, 'v==0'),
        ):
            with self.subTest(wrong=wrong):
                with self.assertRaises((ValueError, AidError)):
                    obligations(compile_source(EMPTY), 'f', [wrong], 'suffix')
                self.assertEqual(rust(EMPTY, 'f', [wrong], True).returncode, 1)

    def test_independent_signal_and_nested_control(self):
        for source in (ABA, EARLY, LAZY, NESTED):
            self.compare(source, [Rule('a', 16, 'v==v'), Rule('b', 16, 'v==v')])
        pair = self.compare(ABA, [Rule('b', 1, 'v==v'), Rule('a', 2, 'i>0')], 'rejected', 'false', 0, 2)
        for instance in pair:
            self.assertEqual([s['signal'] for s in instance['trace']], ['a', 'b', 'a'])
        src = (HERE / 'FrameGatePrefix.aid').read_text(encoding='ascii')
        rules = [Rule(**e) for e in json.loads((HERE / 'framegate-rules.json').read_text())]
        a, b = self.compare(src, rules)
        self.assertEqual(b['queries'], 16)
        wrong = replace(rules[1], predicate='v>=3')
        for instance in self.compare(src, [rules[0], wrong], 'rejected'):
            self.assertEqual(instance['rule'], 2)
            events = [e for e in instance['trace'] if e['signal'] == 'route']
            self.assertLess(instance['index'], len(events) - 1)
            self.assertEqual(events[instance['index']]['value'], '2')

    def test_framegate_with_skipped_grant(self):
        src = (HERE / 'FrameGatePrefix.aid').read_text(encoding='ascii')
        rules = [Rule(**e) for e in json.loads((HERE / 'framegate-rules.json').read_text())]
        for index, (key, var, new_limit, label) in enumerate(
            [('ready', 'b', 3, 'BUFFER'), ('route', 'p', 2, 'PLANE')]
        ):
            bad = src.replace(f'let mut {var}:', f'let unused=acquire({key}); let mut {var}:').replace(
                f'limit {label}_TRIES', f'limit {new_limit}'
            )
            # One extra read and one fewer retry keep the same overall budget.
            # Both original 14-clause checks pass before either rule is added.
            for item in self.compare(bad, rules, 'rejected', 'false', 0, index + 1):
                attempts = [int(e['value']) for e in item['trace'] if e['signal'] == key]
                self.assertGreaterEqual(len(attempts), 2)
                self.assertLess(attempts[0], new_limit)

    def test_framegate_plan_and_explicit_rules(self):
        src = (HERE / 'FrameGatePrefix.aid').read_text(encoding='ascii')
        plan = json.loads((HERE.parent / 'lab/framegate.json').read_text(encoding='ascii'))
        rules = [Rule(**e) for e in json.loads((HERE / 'framegate-rules.json').read_text())]
        body = Body(src, compile_source(src), 'queue_frame')
        changes, truncated = jobs(body, plan, OPERATORS)
        self.assertFalse(truncated)
        self.assertEqual(len(changes), 7)
        for change in changes:
            with self.subTest(change=change.label):
                bad = body.apply(change.change)
                try:
                    compile_source(bad)
                except AidError as ex:
                    self.assertEqual(ex.code, 'E72')
                    error = rust(bad, 'queue_frame', rules, True)
                    self.assertEqual(json.loads(error.stderr)['code'], 'E72')
                else:
                    self.compare(bad, rules, 'rejected')

    def test_no_production_syntax_change(self):
        source = EMPTY.replace('uses[]', 'uses[] ensures [all i in 0..reads(s) {i==i}]')
        with self.assertRaises(AidError):
            compile_source(source)
        self.assertEqual(rust(source, 'f', [Rule('s', 1, 'i==0')], True).returncode, 1)

    def test_unknown_solver_does_not_prove(self):
        from unittest.mock import patch

        with tempfile.TemporaryDirectory() as folder:
            stub = Path(folder) / 'z3'
            stub.write_text('#!/bin/sh\nprintf "unknown\\nunknown\\n"\n', encoding='ascii')
            stub.chmod(0o700)
            with patch.dict(os.environ, PATH=folder):
                rule = Rule('s', 4, 'v>6')
                self.assertEqual(
                    solve(obligations(compile_source(specimen(4)), 'sample', [rule], 'suffix'))['status'],
                    'UNKNOWN',
                )
                error = rust(specimen(4), 'sample', [rule], expected_error=True)
                self.assertEqual(error.returncode, 2)
                self.assertIn(b'E74', error.stderr)


if __name__ == '__main__':
    unittest.main()
