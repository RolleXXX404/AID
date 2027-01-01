"""Partial application preserves flags, module boundaries and grouped argument positions."""

from dataclasses import replace
from itertools import product
from pathlib import Path
import subprocess
import sys
import unittest

from abi import describe
from check import compile_source
from model import run
from specialize import _verify, binding, specialize
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
FLAGS = (ROOT / 'examples/systems/flags.aid').read_text('ascii')
SCREEN = """proc screen(enabled: bool, input: signal<u32>) -> bool uses[acquire(input)]
    ensures [!enabled => reads(input)==0, enabled => reads(input)==1,
             result==(enabled && observed(input,0)!=0)] {
    return enabled && acquire(input)!=0;
}"""
WORK = """workspace W { src: loan buffer<u32,4>; dst: buffer<u32,4>; }
internal proc put(w:edit W, k:u32)->u32 uses[read(w),write(w)]
    ensures [result==0,w.dst[0]==w.src[1]+%k] {
    w.dst[0]=w.src[1]+%k;
    return 0;
}
proc apply(enabled:bool,w:edit W,k:u32)->u32 uses [read(w),write(w)]
    ensures[!enabled=>result==7 && unwritten(w),
            enabled=>result==0 && w.dst[0]==w.src[1]+%k] {
    if !enabled {return 7;}
    return put(&mut w,k);
}"""
MODULE = """module device {
    pub proc level(k:u32,n:u32)->u32 uses[] {
        return when(n) {
            0 -> k
            1 -> k
            else -> 5
        };
    }
}"""
PLAIN = """proc mode(x:u32)->bool uses[] {return x==1 || true;}"""
ORDER = """proc init(level:u32,changed:bool)->bool uses[]{return changed || level>0;}
internal proc invert(n:bool)->bool uses[]{return !n;}
proc apply(pre:bool)->bool uses[]{return invert(pre);}"""


def variants():
    for src, entry, arg, values in [
        (FLAGS, 'toggle', 'x', (False, True)),
        (FLAGS, 'choose', 'b', (False, True)),
        (FLAGS, 'choose', 'x', (0, 3, 2**32 - 1)),
        (PLAIN, 'mode', 'x', (0, 1)),
        (ORDER, 'apply', 'pre', (False, True)),
        (ORDER, 'init', 'level', (0, 1)),
        (WORK, 'apply', 'enabled', (False, True)),
        (WORK, 'apply', 'k', (0, 1, 2**32 - 1)),
        (MODULE, 'device::level', 'k', (42,)),
        (SCREEN, 'screen', 'enabled', (False, True)),
    ]:
        for value in values:
            yield src, entry, arg, value


def cases():
    for src, entry, arg, value in variants():
        yield specialize(src, arg, value, proc=entry), 'OK'


class FlagSpecialization(unittest.TestCase):
    def test_strict_input_and_output_types(self):
        for text, expected in (('b=true', True), ('b=false', False)):
            name, value = binding(text)
            self.assertEqual(name, 'b')
            self.assertIs(value, expected)
        for text in ('b=TRUE', 'b=True', 'b=false;', 'b=true//ok', 'b= true'):
            with self.assertRaises(ValueError):
                binding(text)
        for bad in (0, 1, 'true', None, 1.0):
            with self.assertRaises(ValueError):
                specialize(FLAGS, 'b', bad, proc='choose')
        with self.assertRaises(ValueError):
            specialize(FLAGS, 'x', True, proc='choose')
        with self.assertRaises(ValueError):
            specialize(WORK, 'w', True)
        with self.assertRaises(AidError) as err:
            specialize(SCREEN.replace('!enabled => reads(input)==0', 'enabled'), 'enabled', True)
        self.assertEqual(err.exception.code, 'E72')

    def test_selected_signature_and_truth_table(self):
        generic = compile_source(FLAGS)
        for b in (True, False):
            m = compile_source(specialize(FLAGS, 'b', b, proc='choose'))
            symbol = 'choose__b_' + str(b).lower()
            self.assertEqual(list(m.exports), [symbol])
            for x, y in product((0, 5, 2**32 - 1), repeat=2):
                self.assertEqual(run(generic, 'choose', [b, x, y]), run(m, symbol, [x, y]))
            _verify(generic.procs['choose'], m.procs[symbol], 'b', b, 'AID_BOUND_b_1')
            with self.assertRaisesRegex(ValueError, 'binding'):
                _verify(generic.procs['choose'], m.procs[symbol], 'b', int(b), 'AID_BOUND_b_1')
            with self.assertRaisesRegex(ValueError, 'binding'):
                _verify(generic.procs['choose'], m.procs[symbol], 'b', not b, 'AID_BOUND_b_1')
        text = specialize(FLAGS, 'x', 8, proc='choose')
        self.assertNotIn('u1 ', text)
        clone = compile_source(text)
        self.assertEqual(run(clone, 'choose__x_8', [True, 9])['result'], 8)

    def test_ownership_effects_and_workspace_offsets(self):
        generic = compile_source(WORK)
        for key, value in [('k', 4), ('enabled', True), ('enabled', False)]:
            m = compile_source(specialize(WORK, key, value, proc='apply'))
            self.assertTrue(m.procs['put'].effectful)
            self.assertEqual(len(m.exports), 1)
            (p,) = m.exports.values()
            self.assertEqual(p.workspaces[0].first, int(key == 'k'))
            (info,) = describe(m)['procedures']
            self.assertEqual(len(info['arguments']), 2)
            self.assertEqual(info['workspaces'][0]['access'], 'edit')
            for n, flag in product((0, 2**32 - 1), (True, False)):
                w = dict(src=[2, n, 4, 8], dst=[99] * 4)
                args = [value, w, n] if key == 'enabled' else [flag, w, value]
                selected = [w, n] if key == 'enabled' else [flag, w]
                self.assertEqual(run(m, p.name.s, selected), run(generic, 'apply', args))
            with self.assertRaisesRegex(ValueError, 'changed'):
                _verify(generic.procs['apply'], replace(p, workspaces=()), key, value)

    def test_helper_boundary_and_newline_separated_labels(self):
        for arg, value, entry in [('level', 2, 'init'), ('pre', False, 'apply')]:
            m = compile_source(specialize(ORDER, arg, value, proc=entry))
            self.assertEqual(set(m.exports), {entry + '__' + arg + '_' + str(value).lower()})
            self.assertTrue(m.procs['invert'].internal)
        m = compile_source(specialize(MODULE, 'k', 42, proc='device::level'))
        self.assertEqual([run(m, next(iter(m.exports)), [n])['result'] for n in (0, 1, 2)], [42, 42, 5])

    def test_pipe_recompiles_and_never_introduces_a_read(self):
        for flag in (False, True):
            name = 'screen__enabled_' + str(flag).lower()
            p = subprocess.run(
                [
                    sys.executable,
                    '-B',
                    ROOT / 'aid',
                    'specialize',
                    '-',
                    '--bind',
                    'enabled=' + str(flag).lower(),
                ],
                input=SCREEN.encode(),
                capture_output=True,
                check=True,
                timeout=30,
            )
            m = compile_source(p.stdout.decode())
            for value in (0, 1, 2**32 - 1):
                out = run(m, name, [dict(reads=[value] if flag else [])])
                self.assertIs(out['result'], flag and value != 0)
                self.assertEqual(out['events'], [['acquire', 'input']] if flag else [])

    def test_constant_gate_removes_only_the_disabled_acquire(self):
        from aidllvm import emit_bundle

        for flag in (False, True):
            source = specialize(SCREEN, 'enabled', flag)
            for target in ('aarch64', 'riscv64', 'x86_64'):
                ir = compile_source(source, target).ir
                self.assertEqual(ir.count('load atomic i32'), 1)
                for opt in (1, 2, 3):
                    with self.subTest(target=target, flag=flag, level=opt):
                        files = emit_bundle(ir, target, opt, no_builtins=True)
                        self.assertEqual(files['ir'].count(b'load atomic i32'), int(flag))
                        if target == 'aarch64':
                            self.assertEqual(files['asm'].count(b'ldar\t'), int(flag))
