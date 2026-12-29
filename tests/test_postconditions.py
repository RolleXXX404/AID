"""Public proof boundary. These tests are in the full profile with libz3."""

from dataclasses import replace
from hashlib import sha256
from itertools import permutations
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import MagicMock, patch

from abi import describe, interface
from bundle import generate
from check import compile_source, compile_with_proofs
from diagnostics import diagnostic
from flow import Graph, Ref, Stage, render
from incremental import ObjectSession, batch
from model import run
from postcheck import Obligations
import solver_bridge
from specialize import specialize, _verify
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
CONTRACTS = ROOT / 'examples/contracts'
RELAY = (CONTRACTS / 'relay.aid').read_text(encoding='ascii')
BOUNDS = (CONTRACTS / 'bounds.aid').read_text(encoding='ascii')
BAD = RELAY.replace('stage output.count = next;', 'stage output.count = 0;')
M = (1 << 64) - 1


def invoke(*args):
    return subprocess.run(
        [sys.executable, '-B', ROOT / 'aidc.py', *args],
        cwd=ROOT,
        text=True,
        capture_output=True,
        timeout=30,
    )


class ContractTests(unittest.TestCase):
    def reject(self, source, code):
        with self.assertRaises(AidError) as error:
            compile_source(source)
        self.assertEqual(error.exception.code, code, error.exception)
        return error.exception

    def test_snapshots_and_exits(self):
        module = compile_source(RELAY)
        for tag, count, status in [(0, 1, 'Stale'), (0, M, 'Stale'), (7, M, 'Overflow'), (7, M - 1, 'Ok')]:
            src = dict(row=dict(tag=tag, count=count), head=0xFFFF_FFFF, next=0)
            dst = dict(row=dict(tag=21, count=10), tail=1, next=2)
            result = run(module, 'relay', [src, dst, 7])
            self.assertEqual(result['variant'], 'Relay.' + status)
            if status == 'Ok':
                self.assertEqual(result['slots']['output']['row'], dict(tag=7, count=M))
                self.assertEqual(result['events'][-2:], [['release', 'output', 2], ['release', 'input', 0]])
            else:
                self.assertEqual(result['slots']['output'], dst)
                self.assertEqual(result['receipts']['input'], src)
                self.assertFalse(any(x[0] == 'release' for x in result['events']))

    def test_wrong_value_has_replayable_counterexample(self):
        error = self.reject(BAD, 'E72')
        data = json.loads(diagnostic('relay.aid', BAD, error, 'json'))
        self.assertEqual((data['line'], data['column'], data['end_column']), (12, 27, 29))
        self.assertEqual([x['line'] for x in data['notes']], [22, 4])
        model = data['counterexample']
        self.assertEqual((model['condition'], model['cause'], model['result']), (5, 'false', '0'))
        self.assertEqual(
            model['actions'],
            [dict(action='publish', resource='output'), dict(action='consume', resource='input')],
        )
        inputs = {k: int(v) for k, v in model['inputs'].items()}
        self.assertEqual(inputs['expected'], inputs['input.tag'])
        self.assertLess(inputs['input.count'], M)
        faulty = BAD[: BAD.index('ensures')] + BAD[BAD.index('] {') + 2 :]
        out = run(
            compile_source(faulty),
            'relay',
            [
                dict(row=dict(tag=inputs['input.tag'], count=inputs['input.count']), head=0, next=1),
                dict(row=dict(tag=0, count=0), tail=0, next=1),
                inputs['expected'],
            ],
        )
        self.assertNotEqual(out['slots']['output']['row']['count'], inputs['input.count'] + 1)

    def test_structural_errors_and_ghost_reads(self):
        for changed, expected in [
            ('ensures []', 'E70'),
            ('ensures [result]', 'E71'),
            ('ensures [x]', 'E70'),
            ('ensures [next == 1]', 'E70'),
            ('ensures [published(input)]', 'E70'),
            ('ensures [retained(output)]', 'E70'),
            ('ensures [acquire(input)==1]', 'E70'),
            ('ensures [result == 0]', 'E71'),
            ('ensures [input.tag == result]', 'E71'),
            ('ensures [code(input.tag) == 1]', 'E71'),
            ('ensures [input.tag]', 'E71'),
            ('ensures [!input.tag]', 'E71'),
        ]:
            with self.subTest(changed=changed):
                self.reject(
                    RELAY[: RELAY.index('ensures')] + changed + RELAY[RELAY.index('] {') + 1 :], expected
                )
        self.reject(RELAY.replace('add_checked(input.count', 'add_checked(expected'), 'E38')
        self.reject(RELAY.replace('stage output.tag = expected;', ''), 'E32')
        self.reject('proc f(v:view<u32,1>)->u32 uses[] ensures [v[0]==0]{return 0;}', 'E21')
        self.reject('proc f(result:u32)->u32 uses[] ensures [result==0]{return 0;}', 'E70')

    def test_cancelled_output_is_undefined_and_short_circuited(self):
        src = (
            'proc f(q:slot<u32,1>,x:u32)->u32 uses[publish(q) on 0] '
            'ensures [CLAIM] {guard x>0 else {cancel q->1;} stage q[0]=x; publish q->0;}'
        )
        for claim in (
            'published(q) => q[0]==x',
            'cancelled(q) || q[0]==x',
            '!(published(q) && q[0]!=x)',
            'result==0 => x>0 => q[0]==x',
        ):
            compile_source(src.replace('CLAIM', claim))
        for claim in ('q[0]==x', 'q[0]==x || cancelled(q)', 'q[0]==0 || published(q)'):
            err = self.reject(src.replace('CLAIM', claim), 'E72')
            self.assertEqual(err.counterexample['cause'], 'undefined')
            self.assertEqual(err.counterexample['inputs'], dict(x='0'))

    def test_arithmetic_range_is_an_obligation(self):
        for width in (32, 64):
            mask = (1 << width) - 1
            base = f'proc f(x:u{width})->u{width} uses[] ensures [result == EXPR] {{return BODY;}}'
            for op, value in [('+', '1'), ('-', '1'), ('*', '2')]:
                checked, modular = f'x {op} {value}', f'x {op}% {value}'
                src = base.replace('BODY', modular)
                compile_source(src.replace('EXPR', modular))
                error = self.reject(src.replace('EXPR', checked), 'E72')
                self.assertEqual(error.counterexample['cause'], 'undefined')
                x = int(error.counterexample['inputs']['x'])
                self.assertTrue({'+': x == mask, '-': x == 0, '*': x > mask // 2}[op])
            src = base.replace('BODY', 'x')
            self.reject(src.replace('EXPR', f'x << {width}'), 'E72')
            compile_source(src.replace('EXPR', 'x << 0'))

    def test_symbolic_acquires_are_fresh(self):
        src = (
            'proc f(s:signal<u32>)->u32 uses[acquire(s)] ensures [result==0] {'
            'let x=acquire(s);let y=acquire(s);return x -% y;}'
        )
        inputs = self.reject(src, 'E72').counterexample['inputs']
        self.assertNotEqual(inputs['acquire(s)#1'], inputs['acquire(s)#2'])
        compile_source(src.replace('let y=acquire(s);', 'let y=x;'))

    def test_row_snapshot_and_domain(self):
        source = (
            'enum Kind:u32{A=0;B=3;}record X{k:Kind;}'
            'proc f(v:X)->Kind uses[read(v)] ensures [code(result)==0 || code(result)==3,'
            'result==v.k] {return v.k;}'
        )
        module = compile_source(source)
        self.assertEqual(run(module, 'f', [dict(k='Kind.B')])['variant'], 'Kind.B')
        with self.assertRaises(ValueError):
            run(module, 'f', [dict(k=2)])
        self.reject(source.replace('code(result)==3', 'code(result)==4'), 'E72')
        self.reject(source.replace('result==v.k', 'result < v.k'), 'E71')
        view = 'proc get(v:view<u32,2>,i:u32)->u32 uses[read(v)] ensures [i==0 => result==v[0], i==1 => result==v[1]] {guard i<2 else{return 0;}return v[i];}'
        compile_source(view, 'wasm32')
        self.reject(view.replace('v[1]', 'v[0]'), 'E72')
        self.reject(view.replace('v[1]', 'v[2]'), 'E24')
        self.reject(view.replace('v[1]', 'v[i]'), 'E70')

    def test_phi_and_multiple_dispositions(self):
        src = (
            'proc pair(a:slot<u32,1>,b:slot<u32,1>,x:u32)->u32 '
            'uses[publish(a) on 0,publish(b) on 1] ordered [a,b] '
            'ensures [x==0 => published(a) && a[0]==11 && cancelled(b), '
            'x!=0 => cancelled(a) && published(b) && b[0]==22] {'
            'if x==0{stage a[0]=11;stage b[0]=12;}else{stage b[0]=22;stage a[0]=21;}'
            'if x==0{finish [publish a,cancel b]->0;}else{finish [cancel a,publish b]->1;}}'
        )
        self.assertEqual(compile_source(src).ir.count('phi i32'), 2)
        self.reject(src.replace('stage b[0]=22', 'stage b[0]=11'), 'E72')
        self.reject(src.replace('stage a[0]=11;', ''), 'E37')
        self.reject(src.replace('publish a,cancel b', 'cancel b,publish a'), 'E61')

    def test_no_runtime_or_abi_cost(self):
        plain = RELAY[: RELAY.index('ensures')] + RELAY[RELAY.index('] {') + 2 :]
        mod, ref = compile_source(RELAY), compile_source(plain)
        self.assertEqual(mod.ir, ref.ir)
        (item,) = describe(mod)['procedures']
        self.assertEqual(len(item.pop('ensures')), 5)
        self.assertEqual(item, describe(ref)['procedures'][0])
        for kind in ('c', 'rust'):
            self.assertIn('ensures ', interface(mod, kind))
        self.assertIn('ensures ', render(mod.procs['relay'], mod.graphs['relay']))

    def test_three_resources_follow_each_declared_order(self):
        source = (CONTRACTS / 'fanout.aid').read_text(encoding='ascii')
        cursors = {'dst': '%p1tail', 'log': '%p2tail', 'src': '%p0head'}
        success = {'dst': 'publish dst', 'log': 'publish log', 'src': 'consume src'}
        failure = {'dst': 'cancel dst', 'log': 'cancel log', 'src': 'retain src'}
        for order in permutations(cursors):
            text = source.replace('ordered [dst, log, src]', 'ordered [' + ', '.join(order) + ']')
            for actions in (success, failure):
                text = text.replace(', '.join(actions.values()), ', '.join(actions[x] for x in order))
            module = compile_source(text)
            releases = [
                line.split('ptr ')[1].split()[0]
                for line in module.ir.splitlines()
                if 'store atomic' in line
            ]
            self.assertEqual(releases, [cursors[n] for n in order])
            src = dict(row=dict(tag=7, kind='Priority.Urgent', flags=255), head=40, next=41)
            dst = dict(row=dict(tag=0, lane=0, flags=0), tail=9, next=10)
            log = dict(row=dict(tag=1, lane=1, kind=1), tail=0xFFFF_FFFF, next=0)
            good = run(module, 'fanout', [src, dst, log, 7])
            self.assertEqual(good['result'], 20)
            self.assertEqual(good['slots']['log']['row']['lane'], 4)
            self.assertEqual(tuple(n for op, n, *_ in good['events'] if op == 'release'), order)
            bad = run(module, 'fanout', [src, dst, log, 8])
            self.assertEqual(bad['result'], 21)
            self.assertEqual([x[:2] for x in bad['events'][1:]], [failure[k].split() for k in order])
            self.assertEqual(bad['slots'], {'dst': dst, 'log': log})
            with self.assertRaises(ValueError):
                run(module, 'fanout', [dict(src, row=dict(src['row'], kind=2)), dst, log, 7])

    def test_revalidate_graph_before_lowering(self):
        mod = compile_source(RELAY)
        blocks = list(mod.graphs['relay'].blocks)
        last = blocks[-1]
        instructions = tuple(
            replace(x, value=Ref(0, 64)) if isinstance(x, Stage) and x.index == 1 else x
            for x in last.instructions
        )
        blocks[-1] = replace(last, instructions=instructions)
        mod.graphs['relay'] = Graph(tuple(blocks))
        with self.assertRaises(AidError) as error:
            _ = mod.ir
        self.assertEqual(error.exception.code, 'E72')
        with self.assertRaises(AidError):
            Obligations(mod.procs['relay'], mod.graphs['relay']).summary()

    def test_solver_failures_are_fatal_even_after_success(self):
        mod = compile_source(BOUNDS)
        with patch('solver_bridge.C.CDLL', side_effect=OSError('missing')):
            self.reject(BOUNDS, 'E74')
            with self.assertRaises(AidError):
                _ = mod.ir
            self.assertIn('ret i32 1', compile_source('proc f()->u32 uses[]{return 1;}').ir)
        with patch('solver_bridge.solve', side_effect=solver_bridge.SolverError('unknown')):
            self.reject(RELAY, 'E74')
        with patch('solver_bridge.solve', return_value=(0, {'site': 999})):
            self.reject(BOUNDS, 'E74')
        with self.assertRaises(solver_bridge.SolverError):
            solver_bridge.solve('(this-is-not-a-command)', 1, ['ret', 'site'])

    def test_bad_witnesses_are_solver_failures_not_counterexamples(self):
        source = 'proc f(x:u32)->u32 uses[] ensures [result!=x] {return x;}'
        good = (
            b'((p0 #x00000000)\n (ret #x00000000) (site #x00000000) '
            b'(coverage #x00000001) (d0 #x00000001))'
        )
        for reply, code in (
            (good, 'E72'),
            (good[1:], 'E74'),
            (good[:-1], 'E74'),
            (b'junk' + good, 'E74'),
            (good + b'\nunknown', 'E74'),
            (good + b'\xff', 'E74'),
            (good.replace(b') (site', b' site'), 'E74'),
            (good.replace(b'p0', b'site'), 'E74'),
            (good.replace(b'(p0 #x00000000)', b''), 'E74'),
            (good.replace(b'p0 #x00000000', b'p0 #x0'), 'E74'),
            (good.replace(b'p0 #x00000000', b'p0 #x0000000100000000'), 'E74'),
            (good.replace(b'ret #x00000000', b'ret #x0000000000000000'), 'E74'),
        ):
            lib = MagicMock()
            lib.Z3_eval_smtlib2_string.side_effect = [b'', b'sat', reply]
            with self.subTest(reply=reply), patch('solver_bridge.C.CDLL', return_value=lib):
                error = self.reject(source, code)
                self.assertEqual(hasattr(error, 'counterexample'), code == 'E72')
                lib.Z3_del_context.assert_called_once()

    def test_solver_word_sizes_are_per_symbol(self):
        query = '(declare-const x (_ BitVec 64))\n(define-fun y () (_ BitVec 32) #x00000001)\n'
        good = '((y #x00000001) (x #xffffffffffffffff))'
        self.assertEqual(solver_bridge.decode_model(query, ['x', 'y'], good), {'x': 2**64 - 1, 'y': 1})
        for bad in (query + query, query.replace('64', '32'), query.replace('x ', 'z ')):
            with self.assertRaises(solver_bridge.SolverError):
                solver_bridge.decode_model(bad, ['x', 'y'], good)
        with self.assertRaises(solver_bridge.SolverError):
            solver_bridge.solve(query, 1, ['x', 'x'])

    def test_solver_selects_the_tactic_once_per_program(self):
        source = 'proc f(x:u32)->u32 uses[] ensures [' + ','.join(['result==x'] * 80) + '] {return x;}'
        with patch('solver_bridge.check_command', wraps=solver_bridge.check_command) as tactic:
            _, (proof,) = compile_with_proofs(source)
        # One selection for the C API and one for the exported replay file.
        self.assertEqual(tactic.call_count, 2)
        self.assertEqual(proof.query.count('(check-sat)'), 80)

    def test_specialization_preserves_typed_clauses(self):
        src = 'const AID_BOUND_expected_64:u32=0;\n' + RELAY
        text = specialize(src, 'expected', M)
        self.assertIn('const AID_BOUND_expected_64_: u64', text)
        clone = compile_source(text).procs[f'relay__expected_{M}']
        self.assertEqual(len(clone.ensures), 5)
        original = compile_source(src).procs['relay']
        with self.assertRaisesRegex(ValueError, 'postconditions'):
            _verify(original, replace(clone, ensures=()), 'expected', M, 'AID_BOUND_expected_64_')
        with self.assertRaises(AidError):
            specialize(BAD, 'expected', 0)
        code = (
            'proc a(n:u32)->u32 uses[] ensures result == n; {return n;}'
            'proc b(n:u64)->u64 uses[] ensures [result==n] {return n;}'
        )
        self.assertEqual(len(compile_source(specialize(code, 'n', 1)).constants), 2)

    def test_batch_and_cache_never_skip_proofs(self):
        bad = BOUNDS.replace('result <= LIMIT', 'result < LIMIT')
        cache = ObjectSession()
        data = cache.compile(BOUNDS).data
        with self.assertRaises(AidError):
            cache.compile(bad)
        self.assertEqual(cache.compile(BOUNDS).data, data)
        log = io.StringIO()
        lines = [json.dumps(s).encode() for s in (BOUNDS, bad, BOUNDS)]
        self.assertEqual(batch(lines, log, 'aarch64', 2, True), 1)
        good, bad, repeated = map(json.loads, log.getvalue().splitlines())
        self.assertTrue(good['ok'] and repeated['reused'])
        self.assertEqual(bad['error']['code'], 'E72')
        self.assertNotIn('object_base64', bad)

    def test_command_proofs_and_bundle(self):
        path = CONTRACTS / 'relay.aid'
        (summary,) = json.loads(invoke('prove', path).stdout)
        self.assertEqual((summary['status'], summary['conditions'], summary['exits']), ('proved', 5, 3))
        smt = invoke('prove', path, '--format', 'smt2', '--proc', 'relay').stdout.encode()
        self.assertEqual(smt.count(b'(check-sat)'), 5)
        self.assertEqual(summary['query_sha256'], sha256(smt).hexdigest())
        files, report = generate(compile_source(RELAY), RELAY.encode(), 2, True)
        self.assertEqual(files['proof-relay.smt2'], smt)
        self.assertEqual(report['proofs'], [summary])
        self.assertEqual(report['files']['proof-relay.smt2']['sha256'], summary['query_sha256'])
        self.assertNotEqual(invoke('prove', path, '--proc', 'unknown').returncode, 0)
        self.assertNotEqual(invoke('prove', 'examples/ipc.aid').returncode, 0)

    def test_reports_use_the_verified_query_without_repeating_the_solver(self):
        with patch('solver_bridge.solve', wraps=solver_bridge.solve) as solve:
            module, (proof,) = compile_with_proofs(RELAY)
            self.assertEqual(proof.summary()['conditions'], 5)
            self.assertEqual(solve.call_count, 1)
            self.assertTrue(proof.query.startswith(solve.call_args.args[0]))
            files, report = generate(module, RELAY.encode(), 2, True, reviewed=True)
            self.assertEqual(solve.call_count, 2)  # Independent verification before LLVM.
            self.assertEqual(files['proof-relay.smt2'], proof.query.encode('ascii'))
            self.assertEqual(report['proofs'], [proof.summary()])
            self.assertEqual(report['tools']['libz3'], solver_bridge.version())
        with patch('solver_bridge.solve', side_effect=solver_bridge.SolverError('unavailable')):
            with self.assertRaises(AidError) as err:
                generate(module, RELAY.encode(), 2, True)
            self.assertEqual(err.exception.code, 'E74')

    def test_report_for_fused_guards_is_for_the_final_graph(self):
        src = (
            'proc fits(n:u32)->u32 uses[] ensures [result==1 => n>=1 && n<=256] {'
            'guard n>=1 else{return 0;}guard n<=256 else{return 0;}'
            'guard (n & (n-1))==0 else{return 0;}return 1;}'
        )
        with patch('solver_bridge.solve', wraps=solver_bridge.solve) as solve:
            module, (proof,) = compile_with_proofs(src)
            self.assertEqual(solve.call_count, 2)
            self.assertNotEqual(solve.call_args_list[0].args[0], solve.call_args_list[1].args[0])
            self.assertTrue(proof.query.startswith(solve.call_args_list[1].args[0]))
            self.assertEqual(proof.exits, 2)
            generated, info = generate(module, src.encode(), 2, True)
            self.assertEqual(solve.call_count, 3)
            self.assertEqual(generated['proof-fits.smt2'], proof.query.encode())
            self.assertEqual(info['proofs'], [proof.summary()])

    def test_all_commands_block_before_output(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            src = root / 'bad.aid'
            src.write_text(BAD, encoding='ascii')
            sentinel = root / 'out'
            sentinel.write_bytes(b'keep')
            for action in (
                'check',
                'flow',
                'abi',
                'raw',
                'ir',
                'asm',
                'obj',
                'prove',
                'build',
                'run',
                'specialize',
            ):
                out = root / 'build' if action == 'build' else sentinel
                extra = {'run': ['--proc', 'relay'], 'specialize': ['--bind', 'expected=3']}.get(action, [])
                with self.subTest(action=action):
                    result = invoke(action, src, '--diagnostic-format=json', *extra, '-o', out)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(result.stdout, '')
                    self.assertEqual(json.loads(result.stderr)['code'], 'E72')
                    self.assertEqual(sentinel.read_bytes(), b'keep')
                    self.assertFalse((root / 'build').exists())
