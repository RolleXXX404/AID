"""Fresh resource checks, exact backend identity and bounded in-memory reuse."""
from base64 import b64decode
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import aidllvm
from check import compile_source
from incremental import ObjectSession, batch
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
A, B, C = [f'proc f(x:u32)->u32 uses[]{{return x +% {i};}}' for i in (0, 1, 2)]


class ReuseTests(unittest.TestCase):
    def test_edit_regenerate_and_revert(self):
        cache = ObjectSession()
        for source, reuse in ((A, False), (A, True), (B, False), ('// α\r\n' + A, True),
                              (C, False), (B, True), (A.replace('f(', 'g('), False)):
            obj = cache.compile(source)
            self.assertEqual(obj.reused, reuse)
            module = compile_source(source)
            self.assertEqual(obj.data, aidllvm.emit(module.ir, 'aarch64', 'obj'))
            self.assertEqual(obj.symbols, tuple(module.procs))

    def test_no_reuse_across_target_opt_or_relocation(self):
        cache = ObjectSession()
        for target in aidllvm.TARGETS:
            for opt in range(4):
                for pic in ((False,) if target == 'wasm32' else (True, False)):
                    product = cache.compile(A, target, opt, pic=pic)
                    self.assertFalse(product.reused)
                    self.assertTrue(cache.compile(A, target, opt, pic=pic).reused)
                    self.assertEqual(product.data, aidllvm.emit(compile_source(A, target).ir,
                                                               target, 'obj', opt, pic=pic))

    def test_no_skipped_source_checks_or_stale_objects(self):
        from flowcheck import verify_graph
        with patch('lower.verify_graph', wraps=verify_graph) as verify:
            cache = ObjectSession()
            source = (ROOT / 'examples/completion.aid').read_text(encoding='utf-8')
            cache.compile(source)
            before = verify.call_count
            self.assertTrue(cache.compile(source).reused)
            self.assertGreater(verify.call_count, before)
            # Same machine operations, different source contract. Must reject before lookup.
            for bad, code in [(source.replace('on 0', 'on 7'), 'E31'),
                              (source.replace('on 0', 'on 1'), 'E33'),
                              (source.replace('read(c), ', ''), 'E21'),
                              (source.replace('guard c[2]', 'guard c[1]'), 'E38')]:
                with self.subTest(code=code):
                    with self.assertRaises(AidError) as failed:
                        cache.compile(bad)
                    self.assertEqual(failed.exception.code, code)
            self.assertTrue(cache.compile(source).reused)

    def test_lru_pressure_and_clear(self):
        cache = ObjectSession(max_entries=2)
        results = [cache.compile(src).reused for src in (A, B, A, C, A, B)]
        self.assertEqual(results, [False, False, True, False, True, False])
        cache.clear()
        self.assertFalse(cache.compile(A).reused)
        charge = len(compile_source(A).ir.encode()) + len(cache.compile(A).data)
        for size in (0, charge-1, charge):
            cache = ObjectSession(max_bytes=size)
            cache.compile(A)
            self.assertEqual(cache.compile(A).reused, size == charge)
            cache.compile(B)
            self.assertFalse(cache.compile(A).reused)
        none = ObjectSession(max_entries=0)
        self.assertFalse(any(none.compile(A).reused for _ in range(3)))

    def test_invalid_flags_do_not_alias_hits(self):
        for value in (True, -1, 1.0, None):
            with self.assertRaises(ValueError):
                ObjectSession(max_entries=value)
            with self.assertRaises(ValueError):
                ObjectSession(max_bytes=value)
        cache = ObjectSession()
        cache.compile(A, opt=0)
        for fields in (dict(opt=False), dict(opt=0.0), dict(opt=8), dict(pic=0),
                       dict(closed=1), dict(target='wasm32', closed=True),
                       dict(target='wasm32', pic=True), dict(target='unknown')):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                cache.compile(A, **fields)

    def test_no_cache_commit_on_error_and_closed_audit_every_time(self):
        cache = ObjectSession()
        with patch('incremental.aidllvm.emit', side_effect=RuntimeError('backend error')):
            with self.assertRaises(RuntimeError):
                cache.compile(A)
        with patch('incremental.audit.closed', side_effect=ValueError('not closed')):
            with self.assertRaises(ValueError):
                cache.compile(A, closed=True)
            self.assertFalse(cache.compile(A).reused)
            with self.assertRaises(ValueError):
                cache.compile(A, closed=True)
        self.assertTrue(cache.compile(A, closed=True).reused)

    def test_parallel_requests(self):
        session = ObjectSession()
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(session.compile, [A] * 8))
        self.assertEqual(sum(r.reused for r in results), 7)
        self.assertEqual(len({r.data for r in results}), 1)

    def test_batch_jsonl(self):
        lines = [json.dumps(A).encode(), b'{}', b'not-json', b'\xff', b'"\\ud800"',
                 b'"proc broken"', json.dumps(A).encode()]
        output = io.StringIO()
        self.assertEqual(batch(lines, output, 'aarch64', 2, False), 1)
        rows = [json.loads(line) for line in output.getvalue().splitlines()]
        self.assertEqual([r['request'] for r in rows], list(range(1, 8)))
        self.assertFalse(rows[0]['reused'])
        self.assertTrue(rows[-1]['reused'])
        self.assertEqual(rows[0]['object_base64'], rows[-1]['object_base64'])
        self.assertTrue(all('object_base64' not in row and not row['ok'] for row in rows[1:-1]))
        self.assertEqual(rows[-2]['error']['code'], 'E02')
        with self.assertRaisesRegex(ValueError, 'empty'):
            batch([], output, 'aarch64', 2, False)

    def test_cli_batch_matches_individual_object(self):
        data = (json.dumps(A)+'\n') * 2
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / 'requests.jsonl'
            src.write_text(data, encoding='utf-8')
            for path in (str(src), '-'):
                result = subprocess.run([sys.executable, '-B', ROOT / 'aidc.py', 'batch', path,
                                         '--closed', '--target', 'aarch64'], timeout=45,
                                        capture_output=True, input=data, text=True, check=True)
                first, second = [json.loads(s) for s in result.stdout.splitlines()]
                obj = b64decode(first['object_base64'], validate=True)
                self.assertEqual(obj, aidllvm.emit(compile_source(A).ir, 'aarch64', 'obj'))
                self.assertEqual(sha256(obj).hexdigest(), first['sha256'])
                self.assertEqual(second, dict(first, request=2, reused=True))
