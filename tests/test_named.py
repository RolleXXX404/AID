"""Stable loop selection, plus named resource decisions checked at each use."""

from pathlib import Path
import unittest

from abi import describe
from bundle import generate
from check import compile_source, compile_with_proofs
from loopir import Selection
from model import run
from mutation_sites import Body
from specialize import specialize
from syntax import AidError

NAMED = (Path(__file__).resolve().parents[1] / 'verification/mosaic/named.aid').read_text('ascii')
ACT = '[cancel out, retain incoming]'
DECL = f'    finish decline = {ACT};\n'
PLAIN = (
    NAMED.replace(DECL, '')
    .replace('finish decline ->', 'finish ' + ACT + ' ->')
    .replace('grant: ', '')
    .replace('difference: ', '')
)
SIMPLE = 'proc f(x:u32)->u32 uses[]{let mut y=x;reduce: for i in 0..16 {y+%=i;}return y;}'
INNER = 'proc f(x:u32)->u32 uses[]{let mut y=x;outer: for i in 0..3{nested:for j in 0..8{y+%=j;}}return y;}'
SHARED = 'proc f(a:slot<u32,1>,b:receipt<u32,1>,x:u32)->u32 uses[publish(a) on 0,read(b),consume(b) on 0] ordered[a,b]{finish fail=[cancel a,retain b];guard x!=0 else finish fail -> 1; stage a[0]=b[0];finish [publish a,consume b]->0;}'


def named_cases():
    for src in (NAMED, PLAIN, SIMPLE, INNER, SHARED):
        yield src, 'OK'
    yield SHARED.replace('cancel a,retain b', 'retain b,cancel a'), 'E61'
    yield SHARED.replace('cancel a,retain b', 'cancel a'), 'E61'
    yield SHARED.replace('cancel a,retain b', 'cancel a,cancel a'), 'E61'
    yield SHARED.replace('cancel a,retain b', 'publish a,retain b'), 'E31'
    yield SHARED.replace('cancel a,retain b','publish a,consume b').replace('fail -> 1','fail -> 0'), 'E32'
    yield SHARED.replace('cancel a,retain b','publish a,consume b').replace('fail -> 1','fail -> 0').replace('guard x!=', 'stage a[0]=1;guard x!='), 'E38'
    yield SHARED.replace('finish fail -> 1', 'finish fail -> 0'), 'E33'
    yield SHARED.replace('finish fail ->', 'finish missing ->'), 'E61'
    yield SHARED.replace('finish fail -> 1', 'finish [cancel a,retain b] -> 1'), 'E61'
    yield SHARED.replace('finish fail=[', 'finish fail=[cancel a,retain b];finish fail=['), 'E11'
    yield SHARED.replace('guard x!=', 'let other=move b;guard x!='), 'E94'
    yield SHARED.replace('retain b','retain r').replace('guard x!=','let r=move b;guard x!=').replace('b[0]','r[0]').replace('consume b]','consume r]'), 'E20'
    yield SHARED.replace('guard x!=', 'if x==0{finish fail -> 1;}guard x!='), 'OK'
    yield SHARED.replace('finish fail=', 'finish a='), 'E11'
    yield SHARED.replace('finish fail=', 'finish fail=[copy a];finish unused='), 'E61'
    yield SIMPLE.replace('reduce: for', 'bad: let'), 'E80'
    yield INNER.replace('nested:', 'outer:'), 'E11'
    yield SIMPLE.replace('reduce:', 'x:'), 'E11'
    yield SIMPLE.replace('reduce: for i', 'reduce: do i'), 'E80'
    yield SIMPLE.replace('reduce:', 'reduce: for k in 0..0{} reduce:'), 'E11'
    yield 'module hw {pub ' + SIMPLE + '}', 'OK'
    yield 'module hw {pub ' + SHARED + '}', 'OK'
    yield 'module hw {pub const fail:u32=1;pub ' + SHARED + '}', 'E87'
    yield 'module hw {pub const reduce:u32=1;pub ' + SIMPLE + '}', 'E87'


class NamedTests(unittest.TestCase):
    def test_examples(self):
        for i, (src, status) in enumerate(named_cases()):
            with self.subTest(case=i):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, status, str(ex))
                else:
                    self.assertEqual(status, 'OK')

    def test_same_checks_and_same_executable(self):
        named, a = compile_with_proofs(NAMED)
        plain, b = compile_with_proofs(PLAIN)
        self.assertEqual(a[0].query, b[0].query)
        self.assertEqual(named.ir, plain.ir)
        for tag, status in (([0] * 4, 2), ([12], 3), ([0, 41], 0)):
            inputs = [dict(row=[9], head=7, next=8), dict(row=[26], tail=19, next=20), dict(reads=tag), 41]
            observed = run(named, 'hand', inputs)
            self.assertEqual(observed, run(plain, 'hand', inputs))
            self.assertEqual(observed['result'], status)
        body = Body(SHARED, compile_source(SHARED), 'f')
        edits = [
            item
            for item in body.generate(['finish'])
            if any('retain' in e['original'] for e in body.describe(item))
        ]
        self.assertGreaterEqual(len(edits), 2)
        self.assertIn('finish fail', specialize(SHARED, 'x', 9, proc='f'))

    def test_relocation_nested_and_report(self):
        policy = Selection.parse('auto', ['grant=keep', 'difference=4'])
        opts = policy.arguments()
        self.assertIn('--loop-at=grant=keep', opts)
        m = compile_source(NAMED, loops=policy)
        shifted = compile_source('// new heading\n\n' + NAMED, loops=policy)
        self.assertEqual(m.ir, shifted.ir)
        grant = m.procs['hand'].loop_labels['grant']
        diff = m.procs['changed'].loop_labels['difference']
        self.assertEqual(describe(m)['procedures'][0]['loop_labels']['grant']['kind'], 'do')
        direct = Selection.parse('auto', [f'{grant.line}:{grant.col}=keep', f'{diff.line}:{diff.col}=4'])
        self.assertEqual(m.ir, m.llvm_ir(loops=direct))
        _, info = generate(m, NAMED.encode(), 2, True, loops=policy)
        report = info['loops']
        self.assertEqual(
            {d['label']: d['policy'] for d in report['overrides']}, {'grant': 'keep', 'difference': '4'}
        )
        self.assertEqual({d['label'] for d in report['decisions']}, {'grant', 'difference'})
        inner = compile_source(INNER, loops=Selection.parse('expand', ['nested=keep']))
        self.assertEqual(inner.ir.count('!llvm.loop !'), 3)
        self.assertEqual(run(inner, 'f', [5])['result'], 89)

    def test_no_silent_fallback(self):
        with self.assertRaises(ValueError):
            Selection('expand', (), ('a4',))
        for text, options in [
            (SIMPLE, ['unknown=4']),
            (SIMPLE + SIMPLE.replace('proc f', 'proc g'), ['reduce=4']),
            (SIMPLE, ['reduce=4', 'reduce=8']),
            (SIMPLE, ['reduce=no']),
        ]:
            with self.assertRaises((AidError, ValueError)):
                compile_source(text, loops=Selection.parse('auto', options))
        t = compile_source(SIMPLE).procs['f'].loop_labels['reduce']
        with self.assertRaisesRegex(AidError, 'duplicate loop'):
            compile_source(SIMPLE, loops=Selection.parse('auto', ['reduce=4', f'{t.line}:{t.col}=8']))
