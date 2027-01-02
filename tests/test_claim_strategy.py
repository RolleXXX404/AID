"""Grouped solver plans keep the claims, first failure and UNKNOWN context intact."""

from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

import solver_bridge as solver
from check import compile_source, compile_with_proofs
from model import run
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from syntax import AidError
import unknown_profile
from verification.arithmetic import claim_cost


def spread(join=True, bad=False, invalid=False):
    mode = 'let mut k:u32=7;if x==99{k=8;}' if join else 'let k:u32=7;'
    avoid = ''.join(f'guard x!={i} else return 0;' for i in range(16))
    clauses = []
    for start in range(0, 32, 4):
        terms = [
            'v[19]+4294967295==1' if i == 19 and invalid else f'v[{i}]<9' for i in range(start, start + 4)
        ]
        clauses.append('result==1 => ' + ' && '.join(terms))
    replace = 'v[19]=10;' if bad else ''
    return (
        'proc f(x:u32,v:edit view<u32,32>)->u32 uses[read(v),write(v)] ensures['
        + ','.join(clauses)
        + ']{'
        + avoid
        + mode
        + 'for i in 0..32{v[i]=k;}'
        + replace
        + 'return 1;}'
    )


def chain(bad=False):
    # A conditional update with a long chain of bounded word operations.
    checks = ','.join(f'result==1=>data[{j}]==x' for j in range(12))
    extra = 'data[9]=x+%1;' if bad else ''
    return (
        'proc f(x:u32,data:edit view<u32,32>)->u32 uses[read(data),write(data)] '
        f'ensures[{checks}]{{guard x!=0 else return 0;for i in 0..12{{data[i]=x;}}'
        'let mut k:u32=x;for i in 0..31{k=(k+%data[i])*%3;}data[31]=k;' + extra + 'return 1;}'
    )


def leading_call():
    return 'fn keep(x:u32)->u32 requires [x<128]=x;\n' + chain().replace(
        'guard x!=0', 'guard x<128 else return 0;let value=keep(x);guard x!=0'
    )


EVENT = """proc f(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)] ensures[
    reads(a)>=1, reads(a)<=4, reads(b)<=4,
    result<3, result==1=>reads(b)==0, result==2=>reads(b)>0,
    reads(b)>0=>before(a,reads(a)-1,b,0),
    all i in 1..4{reads(a)>i=>observed(a,i-1)==0},
    all i in 1..4{reads(b)>i=>observed(b,i-1)==0},
    result==0=>observed(b,reads(b)-1)==1
]{
    do{let x=acquire(a);guard x<2 else return 1;} when x==0 limit 4 exhausted return 1;
    do{let y=acquire(b);guard y<2 else return 2;} when y==0 limit 4 exhausted return 2;
    return 0;
}"""


def plans(width):
    yield spread(), 8, solver.FLAT_CHECK
    yield spread(False), 8, solver.SPLIT_CHECK if width > 1 else '(check-sat)'
    yield chain(), 12, solver.SPLIT_CHECK if width > 1 else solver.CHAIN_CHECK
    yield EVENT, 14, solver.SPLIT_CHECK if width >= 6 else solver.BOUNDED_CONTEXT


def failures():
    yield spread(True, True), 5, 'false'
    yield spread(False, True), 5, 'false'
    yield spread(False, False, True), 5, 'undefined'
    yield chain(True), 10, 'false'
    yield EVENT.replace('before(a,reads(a)-1,b,0)', 'before(b,0,a,reads(a)-1)'), 7, 'false'


def replay_failure(source, witness):
    """Run the same body in the interpreter and check the reported violation."""
    raw = source.split('ensures')[0] + '{' + source.split(']{', 1)[1]
    module = compile_source(raw)
    if witness['condition'] == 7:
        args = [dict(reads=list(map(int, witness['observations'][name]))) for name in ('a', 'b')]
        state = run(module, 'f', args)
        order = [name for op, name, *_ in state['events'] if op == 'acquire']
        require(
            order == witness['acquire_order'] and 'b' in order and order == sorted(order),
            'different or unordered acquisition history',
        )
    else:
        name = 'v' if witness['condition'] == 5 else 'data'
        x = int(witness['inputs']['x'])
        words = [int(witness['inputs'].get(f'{name}[{j}]', 0)) for j in range(32)]
        state = run(module, 'f', [x, words])
        row = state['objects'][name]
        require(state['result'] == 1, 'witness missed the update')
        if name == 'data':
            require(row[9] == (x + 1) % (2**32) and row[9] != x, 'wrong output word')
        elif witness['cause'] == 'false':
            require(row[19] == 10, 'bound actually holds')
        else:
            require(row[19] + (2**32 - 1) >= 2**32, 'addition actually defined')
    require(state['result'] == int(witness['result']), 'wrong reported result')


def shape(n, selects, *, arms=8, tag=''):
    # Cost filter inputs only. Never submitted for proof.
    prefix = '(set-logic QF_BV)\n' + tag
    branch = '(ite p x y) '
    body = '(define-fun data () Bool ' + branch * arms + ')\n'
    rest = '(define-fun v () Bool ' + branch + ')\n'
    return (
        prefix
        + body
        + rest * (selects - arms)
        + ''.join(f'(define-fun claim{i} () Bool true)\n' for i in range(n))
    )


class ProofStrategy(TestCase):
    def test_induction_with_divisions_checks_the_full_formula_once(self):
        source = (Path(__file__).resolve().parents[1] / 'verification/arithmetic/induction_join.aid').read_text('ascii')
        for width in (1, 8):
            with group_claims(width):
                module, (proof,) = compile_with_proofs(source)
                self.assertEqual(proof.query.count(solver.INDUCTION_DIVISION), 2)
                self.assertIn('(bvsdiv ', proof.query)
                self.assertIn('(bvmul ', proof.query)
                self.assertIn('(= coverage #x00000001)', proof.query)
                self.assertEqual(proof.invariant_checks, 2)
                for clause in ('i < 128', 'i > 0', '1 / (128-i) <= 1'):
                    with self.assertRaises(AidError) as err:
                        compile_source(source.replace('i <= 128', clause))
                    self.assertEqual(err.exception.code, 'E88')
                with self.assertRaises(AidError) as err:
                    compile_source(source.replace('uses [write(data)]', 'uses [write(data)] ensures [result!=0]'))
                self.assertEqual(err.exception.code, 'E72')
                full, (extra,) = compile_with_proofs(source.replace('uses [write(data)]', 'uses [write(data)] ensures [result==0]'))
                self.assertNotIn(solver.INDUCTION_DIVISION, extra.query)
                self.assertEqual(full.ir, module.ir)
        with patch.object(solver, 'solve', side_effect=solver.Unknown(1, 'timeout')) as issue:
            with self.assertRaises(AidError) as err:
                compile_source(source)
            self.assertEqual(issue.call_count, 1)
            self.assertEqual(err.exception.code, 'E74')
            self.assertEqual(err.exception.proof['strategy'], solver.INDUCTION_DIVISION)
            self.assertEqual(err.exception.proof['condition'], 1)
            self.assertEqual(err.exception.proof['query'], 2)
            self.assertEqual(solver.check_command(err.exception.unproved_program), solver.INDUCTION_DIVISION)

    def test_timing_harness_rejects_partial_or_reordered_success(self):
        prefix = b''.join(f'(define-fun claim{i} () Bool true)\n'.encode() for i in range(3))
        pair = b'(push 1)\n(assert (not (and claim0 claim1)))\n(check-sat)\n(pop 1)\n'
        last = b'(push 1)\n(assert (not claim2))\n(check-sat)\n(pop 1)\n'
        claim_cost.check_coverage(prefix + pair + last, 2, 'proved')
        claim_cost.check_coverage(prefix + pair, 2, 'E74')
        for script in (
            prefix + pair,
            prefix + last + pair,
            prefix + pair + pair,
            prefix + pair + last + last,
        ):
            with self.assertRaises(ValueError):
                claim_cost.check_coverage(script, 2, 'proved')

    def test_unknown_never_becomes_a_timing_or_a_retry(self):
        info = dict(status='proved', queries=1, command='(check-sat)')
        with (
            patch.object(claim_cost.subprocess, 'run') as invoke,
            patch('sys.stdout', new_callable=StringIO) as out,
        ):
            invoke.return_value.stdout = b'unknown\n'
            invoke.return_value.stderr = b''
            outcomes = claim_cost.compare({}, {'candidate': (b'(check-sat)', info)}, 20)
            self.assertEqual(invoke.call_count, 1)
        self.assertEqual(outcomes, ['replay_unknown'])
        record = json.loads(out.getvalue())['candidate']
        self.assertFalse(record['samples_ms'])
        self.assertNotIn('median_ms', record)
        self.assertNotIn('p95_ms', record)

    def test_select_before_solving(self):
        scalar = '; aid: scalar joins\n'
        event = '; aid: event order\n'
        for n, selects in ((7, 512), (8, 511)):
            self.assertEqual(solver.check_command(shape(n, selects, tag=scalar)), solver.CONTEXT_CHECK)
            self.assertEqual(solver.plan_command(shape(n, selects), 8), '(check-sat)')
        self.assertEqual(solver.check_command(shape(8, 512, tag=scalar)), solver.FLAT_CHECK)
        self.assertEqual(solver.plan_command(shape(8, 512), 1), '(check-sat)')
        self.assertEqual(solver.plan_command(shape(8, 512), 2), solver.SPLIT_CHECK)
        self.assertEqual(solver.plan_command(shape(17, 543), 8), '(check-sat)')
        self.assertEqual(solver.plan_command(shape(17, 544), 8), solver.SPLIT_CHECK)
        self.assertEqual(solver.plan_command(shape(8, 64, tag=event), 5), solver.BOUNDED_CONTEXT)
        self.assertEqual(solver.plan_command(shape(8, 64, tag=event), 6), solver.SPLIT_CHECK)
        for tag, arms in ((event, 7), (scalar + event, 8)):
            self.assertEqual(
                solver.plan_command(shape(8, 64, arms=arms, tag=tag), 8), solver.BOUNDED_CONTEXT
            )
        for extra in ('; aid: indexed history\n', '; aid: symbolic product\n'):
            program = shape(8, 512, tag=extra)
            self.assertEqual(solver.plan_command(program, 8), solver.check_command(program))
        fp = shape(8, 512).replace('QF_BV', 'QF_FPBV')
        self.assertEqual(solver.plan_command(fp, 8), solver.FP_CHECK)

    def test_profiles_caching_and_queries_use_the_same_plan(self):
        reference = {}
        with Session() as session:
            for width in (1, 5, 6, 8):
                with group_claims(width):
                    for source, count, command in plans(width):
                        module, (proof,) = compile_with_proofs(source)
                        info = session.records[-1]
                        prefix = proof.query.partition('(push 1)')[0]
                        # Rendering independently checks the module again.
                        # Its hit has no solver trace of its own.
                        ir = module.ir
                        previous = reference.setdefault(source, (ir, prefix))
                        self.assertEqual((ir, prefix), previous)
                        self.assertEqual(proof.conditions, count)
                        self.assertIn('(set-option :timeout 5000)', prefix)
                        self.assertEqual(proof.query.count(command), (count + width - 1) // width)
                        self.assertEqual(info['strategy'], command)
                        self.assertEqual({q['command'] for q in info['checks']}, {command})
                        self.assertEqual(info['query_sha256'], sha256(proof.query.encode()).hexdigest())
                        self.assertFalse(info['reused'])
                        self.assertTrue(session.records[-1]['reused'])
                        self.assertFalse(session.records[-1]['checks'])

    def test_failures_preserve_order_and_definedness(self):
        for width in (1, 8):
            for source, number, cause in failures():
                with self.subTest(width=width, number=number), group_claims(width):
                    with self.assertRaises(AidError) as err:
                        compile_source(source)
                    self.assertEqual(err.exception.code, 'E72')
                    witness = err.exception.counterexample
                    self.assertEqual((witness['condition'], witness['cause']), (number, cause))
                    replay_failure(source, witness)

    def test_unknown_stops_the_plan_and_cannot_populate_the_cache(self):
        with Session() as session, group_claims(8):
            with (
                patch('solver_bridge.solve_grouped', side_effect=solver.Unknown(1, 'timeout')) as group,
                patch('solver_bridge.solve_span') as refinement,
                self.assertRaises(AidError) as err,
            ):
                compile_source(chain())
            error = err.exception
            self.assertEqual(error.code, 'E74')
            self.assertEqual(group.call_count, 1)
            refinement.assert_not_called()
            self.assertFalse(session.records)
            self.assertEqual(error.proof['strategy'], solver.SPLIT_CHECK)
            self.assertEqual(error.unproved_queries.count(solver.SPLIT_CHECK), 2)
            self.assertNotIn(solver.CHAIN_CHECK, error.unproved_queries)
            with (
                patch('solver_bridge.solve_span', side_effect=solver.Unknown(9, 'timeout')) as refinement,
                self.assertRaises(AidError) as err,
            ):
                compile_source(chain(True))
            error = err.exception
            self.assertEqual(error.code, 'E74')
            self.assertEqual(refinement.call_count, 1)
            self.assertTrue(error.proof['refinement'])
            self.assertEqual(error.proof['condition'], 10)
            self.assertEqual(error.proof['strategy'], solver.CHAIN_CHECK)
            self.assertEqual(error.unproved_queries.count(solver.CHAIN_CHECK), 2)
            self.assertNotIn(solver.SPLIT_CHECK, error.unproved_queries)
            self.assertFalse(session.records)

    def test_older_diagnostic_keeps_its_original_command(self):
        _, (p,) = compile_with_proofs(spread())
        first = p.query.split('(pop 1)')[0] + '(pop 1)\n'
        heading = unknown_profile.HEADER + '\n; procedure f phase ensures query 1 timeout_ms 5000\n'
        for cmd in (solver.FLAT_CHECK, solver.CONTEXT_CHECK):
            raw = (heading + first.replace(solver.FLAT_CHECK, cmd)).encode()
            _, _, command, members = unknown_profile.context(raw)
            self.assertEqual((command, members), (cmd, [0]))

    def test_leading_call_dump_keeps_the_full_schedule_command(self):
        with (
            group_claims(8),
            patch('solver_bridge.solve_grouped', side_effect=solver.Unknown(0, 'timeout')),
            self.assertRaises(AidError) as err,
        ):
            compile_source(leading_call())
        error = err.exception
        self.assertEqual(error.code, 'E74')
        self.assertEqual(error.proof['phase'], 'call')
        self.assertEqual(error.proof['strategy'], solver.SPLIT_CHECK)
        self.assertTrue(
            error.unproved_queries.endswith(
                '(push 1)\n(assert (not claim0))\n' + solver.SPLIT_CHECK + '\n(pop 1)\n'
            )
        )

    def test_misreported_command_is_inconclusive_and_not_cached(self):
        invoke = solver.solve_grouped

        def incorrect(*args, **kwargs):
            decision = invoke(*args, **kwargs)
            kwargs['timings'][-1]['command'] = solver.CHAIN_CHECK
            return decision

        with Session() as session, group_claims(8):
            with (
                patch('solver_bridge.solve_grouped', side_effect=incorrect),
                self.assertRaises(AidError) as err,
            ):
                compile_source(chain())
            self.assertEqual(err.exception.code, 'E74')
            self.assertFalse(session.records)
            compile_source(chain())
            self.assertFalse(session.records[-1]['reused'])
