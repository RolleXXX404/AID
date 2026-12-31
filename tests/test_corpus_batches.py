"""The Rust harness must compare every framed case in order, even across batches."""

from contextlib import redirect_stdout
from io import BytesIO, StringIO
from pathlib import Path
import subprocess
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from verification.rust_frontend import Corpus

BINARY = Path('target/debug/examples/check_corpus')


class CorpusBatches(unittest.TestCase):
    def setUp(self):
        self.corpus = Corpus()
        for i in range(7):
            expr = str(i) if i % 2 == 0 else 'x+1'
            self.corpus.add(f'// шаг {i}\nproc f(x:u32)->u32 uses[]{{return {expr};}}')

    def test_batch_boundaries_preserve_bytes_and_global_order(self):
        for size in (1, 2, 3, 7, 9, None):
            sent = []

            def run(args, **kw):
                self.assertEqual(args, [BINARY, '--group-claims', '8'])
                self.assertEqual(kw['timeout'], 180)
                self.assertTrue(kw['check'])
                data = BytesIO(kw['input'])
                result = bytearray()
                while header := data.readline():
                    target, n = header.split()
                    actual = data.read(int(n))
                    row = self.corpus.cases[len(sent)]
                    self.assertEqual((target.decode(), actual.decode()), row[:2])
                    sent.append(actual)
                    result.extend(
                        f'OK {len(row[3])}\n'.encode() + row[3]
                        if row[2] == 'OK'
                        else (row[2] + '\n').encode()
                    )
                return SimpleNamespace(stdout=bytes(result))

            with (
                redirect_stdout(StringIO()),
                patch('verification.rust_frontend.subprocess.run', side_effect=run) as p,
            ):
                outputs = self.corpus.compare(BINARY, batch_size=size, keep_ir=True, group_size=8)
            self.assertEqual(len(sent), 7)
            self.assertEqual(p.call_count, (6 // (size or 7)) + 1)
            self.assertEqual(outputs, [r[3].decode() for r in self.corpus.cases if r[2] == 'OK'])

    def test_malformed_or_late_answers_stop_the_whole_suite(self):
        _, _, _, ir = self.corpus.cases[0]
        good = f'OK {len(ir)}\n'.encode() + ir
        bad = self.corpus.cases[1][2].encode()
        for reply in (good[:-1], good + b'\n', b'', b'OK -1\n' + ir, b'OK 9999999\n' + ir, b'OK 0\n'):
            with (
                self.assertRaises(ValueError),
                patch(
                    'verification.rust_frontend.subprocess.run', return_value=SimpleNamespace(stdout=reply)
                ) as p,
            ):
                self.corpus.compare(BINARY, batch_size=1)
            self.assertEqual(p.call_count, 1)
        for failure, expected in [
            (SimpleNamespace(stdout=bad), ValueError),
            (SimpleNamespace(stdout=b'E74 1 1\n'), ValueError),
            (subprocess.TimeoutExpired('check_corpus', 180), subprocess.TimeoutExpired),
        ]:
            output = StringIO()
            with (
                redirect_stdout(output),
                self.assertRaises(expected),
                patch(
                    'verification.rust_frontend.subprocess.run',
                    side_effect=[SimpleNamespace(stdout=good), failure],
                ) as p,
            ):
                self.corpus.compare(BINARY, batch_size=1)
            self.assertEqual(p.call_count, 2)
            self.assertNotIn('PASS', output.getvalue())

    def test_invalid_budget_or_empty_input(self):
        with patch('verification.rust_frontend.subprocess.run') as child:
            for size in (0, -1, True, 0.5):
                with self.assertRaises(ValueError):
                    self.corpus.compare(BINARY, batch_size=size)
            with self.assertRaises(ValueError):
                Corpus().compare(BINARY, batch_size=5)
            self.corpus.payload.pop()
            with self.assertRaises(ValueError):
                self.corpus.compare(BINARY, batch_size=5)
        child.assert_not_called()
