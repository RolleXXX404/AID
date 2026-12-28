"""Private names, declared dependencies, linked ABI and source diagnostics."""

from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest

from abi import describe, interface
from bundle import generate
from check import compile_source
from model import run
from specialize import specialize
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / 'examples/modules'
MODULES = (ROOT / 'examples/systems/modules.aid').read_text(encoding='ascii')
LIB = (FOLDER / 'math.aid').read_text(encoding='ascii')
MAIN = (FOLDER / 'main.aid').read_text(encoding='ascii')
MATH = LIB + '\n' + MAIN
TWO = """module rx {pub enum Op:u32{A=0;B=1;}pub fn apply(x:Op)->u32=code(x);}
module tx {pub enum Op:u32{A=0;B=1;}pub fn apply(x:Op)->u32=code(x);}
use tx::apply as send;
proc test()->u32 uses[]{return send(tx::Op.B) +% rx::apply(rx::Op.A);}"""
PUBLIC = """module codec {
    pub record Pair layout(size=16,align=8){first:u32 at 0;second:u64 at 8;}
    pub proc get(p:Pair)->u64 uses[read(p)]{return p.second;}
}
module other {
    pub proc get()->u64 uses[]{return 19;}
}"""


def module_cases():
    yield TWO, 'OK'
    yield TWO.replace('send(tx::Op.B)', 'send(rx::Op.B)'), 'E55'
    yield PUBLIC, 'OK'
    yield PUBLIC.replace('pub record', 'record'), 'E86'
    yield PUBLIC.replace('pub proc get(p', 'proc get(p'), 'E86'
    yield MODULES.replace('pub fn offset', 'fn offset', 1), 'E86'
    yield MODULES.replace('result <= 12, ', ''), 'E16'
    yield MODULES.replace('result <= 12', 'result <= 11'), 'E72'
    yield MODULES.replace('net::rx::offset as rx_offset', 'net::rx::scale as rx_offset'), 'E86'
    yield MODULES.replace('net::rx::offset as rx_offset', 'net::bad::offset as rx_offset'), 'E85'
    yield MODULES.replace('as tx_offset', 'as rx_offset'), 'E87'
    yield MODULES.replace('n is Index', 'n is net::rx::RingIndex'), 'OK'
    yield MATH, 'OK'
    yield MATH.replace('guard n <', 'guard n <='), 'E76'
    yield MATH.replace('use math::LIMIT;', 'use math::LIMIT as next_or_zero;'), 'E87'
    yield MATH.replace('use math::LIMIT;', 'use math::LIMIT as n;'), 'E87'
    yield 'module a { const N:u32=1; }proc f()->u32 uses[]{return a::N;}', 'E86'
    yield 'module a { pub const N:u32=1; }proc f()->u32 uses[]{return N;}', 'E13'
    yield 'module a { pub const N:u32=1; }proc f()->u32 uses[]{return a::N;}', 'OK'
    yield 'module a { pub fn f()->u32=N;} const N:u32=1; proc g()->u32 uses[]{return a::f();}', 'E86'
    yield 'module a {pub fn f()->u32=1;}module a {pub fn g()->u32=2;}', 'E84'
    yield 'module a {pub fn f()->u32=1; pub fn f()->u32=2;}', 'E87'
    yield 'module a {fn f()->u32=1;}proc g()->u32 uses[]{return aidm_1_a_1_f();}', 'E89'
    yield 'module a {pub fn f()->u32=1;}use a::f;proc f()->u32 uses[]{return 0;}', 'E87'
    yield 'module a {pub fn f()->u32=b::g();} module b {pub fn g()->u32=a::f();}', 'E78'
    yield (
        'module a {pub fn choose(x:u32)->u32=when(x){0->1;else->2;};}proc f()->u32 uses[]{return a::choose(1);}',
        'OK',
    )
    yield (
        'module a {pub fn f(x:u32)->u32 requires x<4; ensures result==x;=x;} proc g()->u32 uses[]{return a::f(1);}',
        'OK',
    )
    yield (
        'module a::b {pub fn x()->u32=1;}module a_b {pub fn x()->u32=2;}proc f()->u32 uses[]{return a::b::x()+%a_b::x();}',
        'OK',
    )
    yield 'module a {pub fn x()->u32=1;} use a::x as;', 'E84'
    yield 'module a {pub fn x()->u32=1;', 'E84'
    yield 'module a {pub fn x()->u32=1;}use missing::f;', 'E85'
    yield 'use a;proc f()->u32 uses[]{return 1;}', 'E85'
    yield (
        'module a {pub const WIDTH:u32=4;pub record H{tag:u32;}}use a::H;proc get(p:H)->u32 uses[read(p)]{return p.tag;}',
        'OK',
    )


def check_files(command):
    def execute(*args, expected=0):
        proc = subprocess.run([*command, *args], text=True, capture_output=True, timeout=45)
        if proc.returncode != expected or (proc.stdout if expected else proc.stderr):
            raise ValueError(f'bad CLI response {proc.returncode} {proc.stderr[:500]}')
        return proc.stderr if expected else proc.stdout

    with tempfile.TemporaryDirectory(prefix='aid-files-') as tmp:
        work = Path(tmp)
        lib = work / 'арифметика 1.aid'
        lib.write_bytes(LIB.replace('\n', '\r\n').encode())
        src = work / 'input.aid'
        src.write_text(MAIN, encoding='ascii')
        mode = ['--module', lib]
        if execute('raw', src, *mode) != compile_source(MATH).ir:
            raise ValueError('multi-file IR differs')
        result = json.loads(execute('prove', src, *mode, '--proc', 'math::next'))
        if len(result) != 1 or result[0]['conditions'] != 2:
            raise ValueError('qualified proof filter failed')
        src.write_text(MAIN.replace('guard n <', 'guard n <='), encoding='ascii')
        err = json.loads(execute('check', src, *mode, '--diagnostic-format=json', expected=1))
        if (err['code'], err['line'], err['column'], err['end_column'], err['file']) != (
            'E76',
            7,
            12,
            21,
            str(src),
        ):
            raise ValueError(f'invalid call site {err}')
        witness = err['counterexample']
        if (
            err['notes'][0]['file'] != str(lib)
            or err['notes'][0]['line'] != 4
            or witness['requirement_file'] != str(lib)
            or witness['requirement_line'] != 4
            or witness['arguments'] != {'x': '4096'}
            or witness['callee'] != 'math::next'
        ):
            raise ValueError(f'bad dependency location {err}')
        before = lib.read_bytes()
        src.write_text(MAIN, encoding='ascii')
        result = subprocess.run([*command, 'raw', src, *mode, '-o', lib], capture_output=True, timeout=45)
        if not result.returncode or lib.read_bytes() != before:
            raise ValueError('overwrote a dependency')


class NamespaceTests(unittest.TestCase):
    def test_namespace_matrix(self):
        for i, (src, status) in enumerate(module_cases()):
            with self.subTest(case=i):
                try:
                    m = compile_source(src)
                    _ = m.ir
                except AidError as ex:
                    self.assertEqual(ex.code, status, ex)
                else:
                    self.assertEqual(status, 'OK', src)

    def test_distinct_linkage_and_visibility(self):
        m = compile_source(MODULES)
        self.assertIn('@aid.fn.aidm_3_net_2_tx_6_offset', m.ir)
        self.assertIn('@aid.fn.aidm_3_net_2_rx_6_offset', m.ir)
        self.assertNotIn('BASE', interface(m, 'c'))
        self.assertNotIn('BASE', interface(m, 'rust'))
        self.assertEqual(describe(m)['modules'], ['net::rx', 'net::tx'])
        for n in range(6):
            for tx in range(2):
                out = run(m, 'ring_position', [n, tx])
                expected = 0 if n >= 4 else 64 + n * 8 if tx else 8 + n * 4
                self.assertEqual(out['result'], expected)
        self.assertEqual(run(compile_source(TWO), 'test', [])['result'], 1)
        m = compile_source(PUBLIC)
        self.assertEqual(run(m, 'codec::get', [dict(first=1, second=11)])['result'], 11)
        self.assertEqual(run(m, 'other::get', [])['result'], 19)
        self.assertEqual(len(set(m.exports)), 2)

    def test_cli_files_and_protected_paths(self):
        check_files([sys.executable, '-B', ROOT / 'aidc.py'])

    def test_closed_multifile_build_and_specialization(self):
        m = compile_source(MATH)
        files, report = generate(m, MATH.encode(), 2, True)
        self.assertEqual(report['undefined_symbols'], [])
        self.assertEqual(compile_source(files['source.aid'].decode()).ir, m.ir)
        self.assertIn('proof-aidm_4_math_4_next.smt2', files)
        clone = compile_source(specialize(MATH, 'n', 8))
        self.assertEqual(run(clone, 'next_or_zero__n_8', [])['result'], 9)
