"""Incremental proofs are scoped to a live, bounded, successful revision."""

from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from check import compile_source
from flowcheck import verify_graph
from revisions import ProofSession, frames
from solver_bridge import Unknown
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
HELPER = 'fn bound(x:u32)->u32 requires[x<4] ensures[result<=3]=x;'
CALLER = 'proc pick(y:u32)->u32 uses[] ensures[result<=3]{guard y<4 else return 0;return bound(y);}'
OTHER = 'proc stable(n:u64)->u64 uses[] ensures[result==n]{return n;}'
BASE = HELPER + CALLER + OTHER
BODY = BASE.replace('=x;', '=3;')
LAW = BODY.replace('result<=3]', 'result==3]', 1)
BROKEN = BASE.replace('=x;', '=7;')
POWER = (ROOT / 'examples/arithmetic/sumsq.aid').read_text('ascii')
COLD = 'proc cold(x:u32)->u32 uses[] ensures[result==x]{return x;}'


def stream_case():
    for text, expected in [
        (BASE, (5, 0)),
        ('// перенос\r\n' + BASE, (0, 5)),
        (BODY, (2, 3)),
        (LAW, (4, 1)),
        (BROKEN, 'E72'),
        (BASE.replace('x<4', 'x<0'), 'E75'),
        (BASE.replace('y<4', 'y<=4'), 'E76'),
        (BASE.replace('return n;', 'return n+1;'), 'E16'),
        (BASE, (0, 5)),
        (COLD + BROKEN, 'E72'),
        (COLD, (1, 0)),
        (COLD, (0, 1)),
    ]:
        yield text, expected


class IncrementalProofTests(unittest.TestCase):
    def test_change_helper_then_contract_and_revert(self):
        for size in (1, 8):
            session = ProofSession(group_size=size)
            for source, expect in stream_case():
                if isinstance(expect, str):
                    with self.assertRaises(AidError) as err:
                        session.verify(source)
                    self.assertEqual(err.exception.code, expect)
                    continue
                m, report = session.verify(source)
                self.assertEqual(m.ir, compile_source(source).ir)
                self.assertEqual((report['solver_queries'], report['reused_queries']), expect)
                self.assertEqual(session._proofs.records, [])
                if source == BODY:
                    self.assertEqual([p['reused'] for p in report['procedures']], [False, True, True])
                if source == LAW:
                    self.assertEqual([p['reused'] for p in report['procedures']], [False, False, True])
            session.clear()
            self.assertEqual(session.verify(COLD)[1]['solver_queries'], 1)

    def test_structural_checks_and_ordered_fold_cannot_be_bypassed(self):
        s = ProofSession()
        with patch('check.verify_graph', wraps=verify_graph) as validator:
            s.verify(BASE)
            calls = validator.call_count
            self.assertEqual(calls, 3)
            self.assertEqual(s.verify(BASE)[1]['solver_queries'], 0)
            self.assertEqual(validator.call_count, 2 * calls)
        cut = 'proc g(a:edit view<u32,1>)->u32 uses[read(a),write(a)] ensures[a[0]==1]{a[0]=1;return 0;}'
        s.verify(cut)
        with self.assertRaises(AidError):
            s.verify(cut.replace('edit', 'loan'))
        sq = ProofSession(sums=['power'])
        self.assertEqual(sq.verify(POWER)[1]['sumsq'], ['power'])
        self.assertEqual(sq.verify(POWER)[1]['solver_queries'], 0)
        with self.assertRaisesRegex(AidError, 'E73'):
            sq.verify(POWER.replace('samples[k]', 'samples[0]'))
        self.assertEqual(sq.verify(POWER)[1]['solver_queries'], 0)

    def test_original_and_fused_guards_are_both_checked(self):
        source = """proc capacity(n:u32)->u32 uses[] ensures[result<=1] {
            guard n>=1 else return 0;
            guard n<=32 else return 0;
            guard (n & (n-1))==0 else return 0;
            return 1;
        }"""
        s = ProofSession()
        for hits in (0, 2):
            _, report = s.verify(source)
            self.assertEqual((report['solver_queries'], report['reused_queries']), (2 - hits, hits))
            self.assertEqual(report['procedures'][0]['passes'], 2)
        with self.assertRaisesRegex(AidError, 'E72'):
            s.verify(source.replace('result<=1', 'result==1'))

    def test_unknown_does_not_authorize_a_later_revision(self):
        s = ProofSession()
        s.verify(COLD)
        with patch('solver_bridge.solve', side_effect=Unknown(0, 'deadline')) as wrong:
            for _ in range(2):
                with self.assertRaisesRegex(AidError, 'E74'):
                    s.verify(OTHER)
            self.assertEqual(wrong.call_count, 2)
            self.assertEqual(s.verify(COLD)[1]['solver_queries'], 0)
        with patch('solver_bridge.solve', return_value=None):
            with self.assertRaisesRegex(AidError, 'E74'):
                s.verify(OTHER)
        self.assertEqual(s.verify(OTHER)[1]['solver_queries'], 1)
        with patch('solver_bridge.version', return_value='new engine'):
            self.assertEqual(s.verify(COLD)[1]['solver_queries'], 1)

    def test_digest_alone_never_preserves_a_proof_or_an_event_order(self):
        source = """proc watch(a:signal<u32>,b:signal<u32>)->u32
        uses[acquire(a),acquire(b)] ensures[reads(a)==1,before(a,0,b,0)]{
            let x=acquire(a); let y=acquire(b); return x^y;
        }"""
        changed = source.replace(
            'let x=acquire(a); let y=acquire(b);', 'let y=acquire(b); let x=acquire(a);'
        )
        s = ProofSession(group_size=8)
        with patch('proof_profile.sha256') as digest:
            digest.return_value.hexdigest.return_value = 'same display value'
            s.verify(source)
            self.assertEqual(s.verify(source)[1]['solver_queries'], 0)
            for wrong in (changed, source.replace('before(a,0,b,0)', 'before(b,0,a,0)')):
                with self.assertRaisesRegex(AidError, 'E72') as err:
                    s.verify(wrong)
                self.assertEqual(err.exception.counterexample['condition'], 2)
            self.assertEqual(s.verify(source)[1]['solver_queries'], 0)

    def test_bounded_lru_and_rollback(self):
        for size in (0, 1):
            s = ProofSession(capacity=size)
            for _ in range(2):
                self.assertEqual(s.verify(OTHER)[1]['solver_queries'], 1)
        s = ProofSession()

        def src(i):
            return COLD.replace('cold', f'p{i}')

        for i in range(64):
            self.assertEqual(s.verify(src(i))[1]['solver_queries'], 1)
        with self.assertRaisesRegex(AidError, 'E72'):
            s.verify(src(64) + BROKEN)
        self.assertEqual(s.verify(src(0))[1]['solver_queries'], 0)
        s.verify(src(64))
        self.assertEqual(s.verify(src(1))[1]['solver_queries'], 1)
        self.assertEqual(s.verify(src(0))[1]['solver_queries'], 0)

    def test_boundaries_and_errors_in_a_single_stream(self):
        samples = list(stream_case())
        raw = b'\0'.join(text.encode() for text, _ in samples)
        self.assertEqual(list(frames(BytesIO(raw + b'\0'))), [text.encode() for text, _ in samples])
        self.assertEqual(list(frames(BytesIO(b'\0\0' + b'x' * 70000))), [b'', b'', b'x' * 70000])
        cmd = [sys.executable, '-B', ROOT / 'aid', 'prove', '--incremental', '-']
        result = subprocess.run(cmd, input=raw, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 1)
        self.assertFalse(result.stderr)
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual([r['request'] for r in rows], list(range(1, len(samples) + 1)))
        for row, (_, expected) in zip(rows, samples, strict=True):
            self.assertEqual(row['ok'], isinstance(expected, tuple))
            if row['ok']:
                self.assertEqual((row['solver_queries'], row['reused_queries']), expected)
            else:
                self.assertEqual(row['error']['code'], expected)

    def test_module_locations_and_no_outputs(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            module = folder / 'first.aid'
            module.write_text('module lib {pub ' + HELPER + '}')
            second = folder / 'rest.aid'
            second.write_text('use lib::bound;\n' + CALLER.replace('y<4', 'y<=4'))
            cmd = [
                sys.executable,
                '-B',
                ROOT / 'aid',
                'prove',
                '--incremental',
                '--module',
                module,
                second,
                second,
            ]
            result = subprocess.run(cmd, capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 1)
            rows = [json.loads(line) for line in result.stdout.splitlines()]
            self.assertEqual(len(rows), 2)
            for r in rows:
                e = r['error']
                self.assertEqual((e['code'], e['file'], e['line']), ('E76', str(second), 2))
                self.assertEqual(e['counterexample']['requirement_file'], str(module))
            self.assertEqual(set(folder.iterdir()), {module, second})
