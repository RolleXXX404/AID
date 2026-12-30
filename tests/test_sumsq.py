"""Positive and negative controls for the opt-in ordered sum of squares law."""

from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check import compile_source, compile_with_proofs
from flow import Ref
from model import run
from sumsq import certify, require_sumsq
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = (ROOT / 'examples/arithmetic/sumsq.aid').read_text('ascii')
BASE = """proc power(x:loan buffer<f64,8>)->f64 uses[fp, read(x)] {
    let mut total:f64 = 0.0;
    for i in 0..8 invariant [i<=8] {
        total = total + x[i] * x[i];
    }
    return total;
}"""


def mutants(text):
    for title, old, new in [
        ('initial', '= 0.0;', '= 1.0;'),
        ('negative-zero', '= 0.0;', '= -0.0;'),
        ('last', '0..8', '0..7'),
        ('early', 'total = total +', 'if i==3 { return total; } total = total +'),
        ('repeat', 'x[i] * x[i]', 'x[0] * x[0]'),
        ('neighbour', 'x[i] * x[i]', 'x[i] * x[0]'),
        ('rotate', 'x[i] * x[i]', 'x[(i+1)&7] * x[(i+1)&7]'),
        ('reverse', 'x[i] * x[i]', 'x[7-i] * x[7-i]'),
        ('plain-sum', 'x[i] * x[i]', 'x[i]'),
        ('carry', 'total + x[i]', '1.0 + x[i]'),
        ('order', 'total + x[i] * x[i]', 'x[i] * x[i] + total'),
        ('subtract', 'total +', 'total -'),
        ('second-add', 'x[i] * x[i]', 'x[i] * x[i] + 1.0'),
        ('tail', 'return total;', 'return 0.0;'),
        ('edit', 'loan buffer', 'edit buffer'),
    ]:
        assert text.count(old) == 1
        yield title, text.replace(old, new)


def cases():
    for ty in ('f32', 'f64'):
        src = BASE.replace('f64', ty)
        yield src, 'power', 'OK'
        yield src.replace('= 0.0;', '= 0;'), 'power', 'OK'
        yield src.replace('= 0.0;', '= -0;'), 'power', 'E73'
        for value, code in [('0.0', 'OK'), ('-0.0', 'E73')]:
            yield (f'const INIT:{ty}={value};\n' + src.replace('= 0.0;', '= INIT;')), 'power', code
        yield (
            src.replace('x[i] * x[i]', 'p * p').replace('total = total +', 'let p=x[i]; total = total +'),
            'power',
            'OK',
        )
        for _, text in mutants(src):
            yield text, 'power', 'E73'
        yield src.replace('buffer', 'view'), 'power', 'E73'
        yield src.replace('invariant [i<=8]', 'invariant [i<8]'), 'power', 'E88'
        yield src.replace('x[i] * x[i]', 'x[8] * x[8]'), 'power', 'E24'
        yield src, 'absent', 'E73'
        yield src.replace('proc power', 'fn power'), 'power', 'OK'
        yield 'module stats { pub ' + src + ' }', 'stats::power', 'OK'
        yield 'module stats { pub ' + src + ' }', 'power', 'E73'
    yield EXAMPLE, 'power', 'OK'
    yield EXAMPLE.replace('double(samples[k])', 'double(samples[0])'), 'power', 'E73'
    yield EXAMPLE.replace('double(samples[k])', 'sqrt(double(samples[k]))'), 'power', 'E73'
    yield (
        EXAMPLE.replace('let v = double(samples[k]);', 'let v=samples[k];').replace(
            'v * v;', 'double(v * v);'
        ),
        'power',
        'E73',
    )


def checked(text, name):
    module = compile_source(text)
    return require_sumsq(module, [name])[name]


class OrderedSquares(unittest.TestCase):
    def test_decisions(self):
        for text, name, wanted in cases():
            with self.subTest(name=name, text=text):
                try:
                    law = checked(text, name)
                except AidError as ex:
                    self.assertEqual(ex.code, wanted, str(ex))
                else:
                    self.assertEqual(wanted, 'OK', law)
                    self.assertEqual(law['operations'], ['mul.rne', 'add.rne'])
                    self.assertEqual(law['initial'], '+0')
                    self.assertEqual(law['order'], 'ascending')

    def test_scale_and_index_counterexamples_really_differ(self):
        m, (proof,) = compile_with_proofs(BASE)
        law = require_sumsq(m, ['power'])['power']
        self.assertEqual(law['elements'], 8)
        bad = dict(mutants(BASE))
        x = [-1, 1] + [0] * 6
        self.assertEqual(run(m, 'power', [x])['result'], 2.0)
        # Ordinary counter-only induction intentionally permits this body.
        repeated, (other,) = compile_with_proofs(bad['repeat'])
        self.assertEqual(proof.conditions, other.conditions)
        self.assertEqual(run(repeated, 'power', [x])['result'], 8.0)
        for w, large in [(32, 2**12), (64, 2**27)]:
            x = [large] + [1] * 7
            stable = compile_source(BASE.replace('f64', f'f{w}'))
            reversed_order = compile_source(bad['reverse'].replace('f64', f'f{w}'))
            self.assertEqual(run(stable, 'power', [x])['result'], large**2)
            self.assertEqual(run(reversed_order, 'power', [x])['result'], large**2 + 8)

    def test_cfg_obligation_is_bound_to_consumed_values(self):
        module = compile_source(BASE)
        proc, graph = module.procs['power'], module.graphs['power']
        entry, header, body, exit_block = graph.blocks
        loop, test = header.instructions
        read, read2, mul, add, bind = body.instructions
        for changes in [
            {1: replace(header, instructions=(replace(loop, maximum=7), test))},
            {1: replace(header, end=replace(header.end, no=body.label))},
            {2: replace(body, instructions=(read, replace(read2, args=(Ref(0, 32),)), mul, add, bind))},
            {2: replace(body, instructions=(read, read2, mul, replace(add, args=add.args[::-1]), bind))},
            {2: replace(body, end=replace(body.end, updated=(mul.result,)))},
            {3: replace(exit_block, end=replace(exit_block.end, result=entry.instructions[0].result))},
        ]:
            changed = replace(graph, blocks=tuple(changes.get(i, b) for i, b in enumerate(graph.blocks)))
            with self.assertRaises(AidError) as err:
                certify(proc, changed)
            self.assertEqual(err.exception.code, 'E73')
        with self.assertRaises(AidError):
            require_sumsq(module, ['power', 'power'])

    def test_request_blocks_publication_and_keeps_proof_counts(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'energy.aid'
            src.write_text(BASE)

            def cli(action, *args):
                return subprocess.run(
                    [
                        sys.executable,
                        '-B',
                        ROOT / 'aidc.py',
                        action,
                        src,
                        '--require-sumsq',
                        'power',
                        *args,
                    ],
                    capture_output=True,
                    timeout=60,
                    cwd=ROOT,
                )

            for args in ([], ['--profile']):
                result = cli('prove', *args)
                self.assertEqual(result.returncode, 0, result.stderr)
                data = json.loads(result.stdout)
                row = (data['proofs'] if args else data)[0]
                self.assertEqual(row['conditions'], 2)
                self.assertEqual(row['sumsq']['elements'], 8)
            src.write_text(dict(mutants(BASE))['repeat'])
            for action, flags in [
                ('raw', []),
                ('obj', []),
                ('build', []),
                ('build', ['--also-target', 'wasm32']),
            ]:
                dest = folder / 'unexpected'
                result = cli(action, '-o', dest, '--diagnostic-format=json', *flags)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual(json.loads(result.stderr)['code'], 'E73')
                self.assertFalse(dest.exists())
                self.assertEqual(result.stdout, b'')
