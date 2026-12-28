"""Public CLI and diagnostic regression tests. No LLVM library required."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check import compile_source
from diagnostics import diagnostic
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
EDGE = '''proc get(a: view<u64,8>, i:u64) -> u64 uses [read(a)] {
    guard i <= 8 else {return 1;}
    return a[i];
}
'''


def invoke(*args):
    return subprocess.run([sys.executable, '-B', ROOT / 'aidc.py', *args], cwd=ROOT,
                          capture_output=True, text=True, timeout=20)


class DiagnosticTests(unittest.TestCase):
    def diagnose(self, src):
        with self.assertRaises(AidError) as err:
            compile_source(src)
        return json.loads(diagnostic('test.aid', src, err.exception, 'json'))

    def test_false_branch_and_reversed_comparison(self):
        src = EDGE.replace('i <= 8 else {return 1;}', '8 < i else {return a[i];}').replace(
            '    return a[i];', '    return 0;')
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E24')
        self.assertIn('0..7', data['message'])
        self.assertIn('false branch gives i <= 8', data['notes'][0]['message'])

    def test_path_does_not_include_sibling(self):
        src = '''proc f(x:u32)->u32 uses[] {
            if x == 0 {guard x != 1 else {return 1;} return 0;}
            else {return x + 1;}
        }'''
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E16')
        self.assertIn('2..4294967296', data['message'])
        self.assertEqual(len(data['notes']), 1)
        self.assertIn('x != 0', data['notes'][0]['message'])

    def test_wrapping_loses_bound(self):
        src = '''proc f(x:u32)->u32 uses[] {
            guard x < 10 else {return 0;}
            let n = x +% 1;
            return 1 << n;
        }'''
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E15')
        self.assertIn('0..31', data['message'])
        self.assertIn('0..4294967295', data['message'])
        self.assertEqual([x['line'] for x in data['notes']], [2, 3])
        self.assertIn('+%', data['notes'][1]['message'])

    def test_overflow_path(self):
        src = '''proc f(q:slot<u32,1>, x:u32)->u32 uses[publish(q) on 0] {
            let n=add_checked(x,1) else {return 1;}
            cancel q -> 2;
        }'''
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E30')
        self.assertIn('overflow branch', data['notes'][0]['message'])

    def test_already_staged(self):
        src = '''proc f(q:slot<u32,1>)->u32 uses[publish(q) on 0] {
            stage q[0]=0;
            stage q[0]=1;
            publish q -> 0;
        }'''
        data = self.diagnose(src)
        self.assertEqual((data['code'], data['line'], data['notes'][0]['line']), ('E35', 3, 2))

    def test_missing_token_at_eof(self):
        data = self.diagnose('proc f() -> u32 uses [] {\n')
        self.assertEqual((data['code'], data['line'], data['column'], data['end_column']),
                         ('E02', 2, 1, 1))

    def test_incomplete_block_after_let_points_to_opening_statement(self):
        data = self.diagnose('proc f(x:u32)->u32 uses [] {\n'
                             '  if x < 42 {\n    let y = x;\n  } else { return 0; }\n}')
        self.assertEqual((data['code'], data['line'], data['column']), ('E36', 2, 3))
        self.assertIn('x < 42', data['notes'][0]['message'])

    def test_text_source_and_caret(self):
        src = EDGE.replace('    ', '\t')
        with self.assertRaises(AidError) as err:
            compile_source(src)
        message = diagnostic('edge.aid', src, err.exception)
        lines = message.splitlines()
        self.assertTrue(lines[0].startswith('edge.aid:3:9: E24:'))
        self.assertEqual(lines[1].index('a['), lines[2].index('^'))
        self.assertEqual(lines[4].index('<='), lines[5].index('^^'))


class CliTests(unittest.TestCase):
    def test_no_output_clobber_on_error(self):
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / 'out'
            out.write_text('keep')
            result = invoke('raw', 'verification/broken.aid', '-o', out, '--diagnostic-format=json')
            self.assertEqual(result.returncode, 1)
            self.assertEqual(result.stdout, '')
            self.assertEqual(json.loads(result.stderr)['code'], 'E32')
            self.assertEqual(out.read_text(), 'keep')

    def test_reject_source_alias(self):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / 'source.aid'
            other = Path(work) / 'output'
            src.write_text('proc f()->u32 uses[] {return 0;}')
            aliases = [src]
            if hasattr(os, 'link'):
                other.hardlink_to(src)
                aliases.append(other)
            if hasattr(os, 'symlink') and os.name == 'posix':
                symbolic = Path(work) / 'symbolic'
                symbolic.symlink_to(src)
                aliases.append(symbolic)
            for output in aliases:
                with self.subTest(path=output.name):
                    result = invoke('raw', src, '-o', output)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn('overwrite', result.stderr)
                    self.assertEqual(src.read_text(), 'proc f()->u32 uses[] {return 0;}')

    def test_flow_filter(self):
        result = invoke('flow', 'examples/ring.aid', '--proc', 'post_signal')
        self.assertEqual(result.returncode, 0)
        self.assertIn('cancel q -> 1:u32', result.stdout)
        self.assertIn('publish q -> 0:u32', result.stdout)
        self.assertNotIn('ring_bytes', result.stdout)
        self.assertNotIn('store atomic', result.stdout)

    def test_json_is_for_errors(self):
        result = invoke('run', 'examples/ipc.aid', '--proc', 'ipc_extra',
                        '--args', '[4290772992]', '--diagnostic-format=json')
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stderr, '')
        self.assertEqual(json.loads(result.stdout)['result'], 256)
