"""Regression cases for limit operands, linked constants and original source spans."""

from copy import deepcopy
from pathlib import Path
import unittest

from check import compile_source
from mutation_sites import Body
from semantic_verify import analyze, replay

ROOT = Path(__file__).resolve().parents[1]
SAMPLE = (ROOT / 'verification/sample.aid').read_text(encoding='ascii')
LIB = 'module hw { pub const TRIES: u32 = 4; }\n'


def sample(arg):
    return SAMPLE.replace('limit 4', 'limit ' + arg)


def limits():
    yield 'literal', SAMPLE, '4'
    yield 'root', 'const TRIES: u32 = 4;\n' + sample('TRIES'), 'TRIES'
    yield 'qualified', (ROOT / 'verification/lab/ModuleLimit.aid').read_text(encoding='ascii'), 'hw::TRIES'
    yield 'alias', LIB + 'use hw::TRIES as N;\n' + sample('N'), 'N'
    yield 'private', 'module hw { const TRIES: u32 = 4;\npub ' + sample('TRIES') + '}\n', 'TRIES'


def integer_uses():
    finish = (
        'proc submit(a:slot<u32,1>,b:receipt<u32,1>)->u32 '
        'uses[publish(a) on 0,read(b),consume(b) on 0] ordered[a,b]{'
        'stage a[0]=b[0];finish[publish a,consume b]->CODE;}'
    )
    for kind, token, template, value in (
        ('boundary', 'MAX_READY', SAMPLE.replace('x > 6', 'x > CODE'), '6'),
        ('finish', 'OK', finish, '0'),
    ):
        base = f'const {token}:u32={value};'
        library = 'module board::hw {pub ' + base + '}\n'
        path = f'board::hw::{token}'
        for label, prelude, operand in (
            ('literal', '', value),
            ('root', base + '\n', token),
            ('qualified', library, path),
            ('alias', library + f'use {path} as N;\n', 'N'),
            ('private', 'module inner {' + base + '\npub ', token),
        ):
            yield (
                kind,
                label,
                prelude + template.replace('CODE', operand) + ('}' if label == 'private' else ''),
                operand,
            )


def body(src, name=None):
    module = compile_source(src)
    return Body(src, module, module.resolve(name) if name else next(iter(module.exports)))


class LimitTests(unittest.TestCase):
    def assert_limits(self, src, arg, expected, proc=None):
        b = body(src, proc)
        sites = list(b.generate(['limit']))
        self.assertEqual(len(sites), 2)
        for variant, value in zip(sites, expected, strict=True):
            (edit,) = b.describe(variant)
            self.assertEqual((edit['original'], edit['replacement']), (arg, str(value)))
            line, column = edit['start'].values()
            self.assertTrue(src.splitlines()[line - 1][column - 1 :].startswith(arg.splitlines()[0]))
            # Neither the declaration nor a second use in another procedure changes.
            self.assertEqual(
                b.apply(variant),
                src[: b.start]
                + src[b.start : b.end].replace('limit ' + arg, 'limit ' + str(value), 1)
                + src[b.end :],
            )
        return b

    def test_complete_generator_for_five_spellings(self):
        for label, src, arg in limits():
            with self.subTest(case=label):
                b = self.assert_limits(src, arg, [3, 5])
                self.assertEqual(len(list(b.generate())), 9)

    def test_comparison_and_finish_share_name_resolution(self):
        for kind, label, src, operand in integer_uses():
            with self.subTest(kind=kind, case=label):
                b = body(src)
                sites = list(b.generate([kind]))
                self.assertEqual(len(sites), 3 if kind == 'boundary' else 4)
                changes = [(v, e) for v in sites for e in b.describe(v) if e['original'] == operand]
                self.assertEqual(
                    [e['replacement'] for _, e in changes], ['5', '7'] if kind == 'boundary' else ['1']
                )
                for variant, _ in changes:
                    changed = b.apply(variant)
                    self.assertTrue(changed.startswith(src[: b.start]))
                    self.assertTrue(changed.endswith(src[b.end :]))
                    compile_source(changed)

    def test_finish_requires_a_whole_numeric_result(self):
        src = next(s for kind, label, s, _ in integer_uses() if kind == 'finish' and label == 'qualified')
        b = body(src.replace('->board::hw::OK;', '->board::hw::OK + 0;'))
        self.assertEqual(len(list(b.generate(['finish']))), 3)

    def test_nominal_constants_are_not_integer_mutations(self):
        src = (
            'module hw {pub enum Mode:u32 {On=1; Off=0;} pub const ON:Mode=Mode.On;}'
            'proc same(m:hw::Mode)->u32 uses[]{if m==hw::ON {return 1;} return 0;}'
        )
        self.assertEqual(list(body(src).generate(['boundary'])), [])

    def test_namespace_beats_root_spelling(self):
        first = 'module hw { const TRIES: u32 = 4;\npub ' + sample('TRIES') + '}\n'
        second = 'module io { const TRIES: u32 = 12;\npub ' + sample('TRIES') + '}\n'
        root = 'const TRIES: u32 = 9;\n' + sample('TRIES')
        src = first + second + root
        for proc, edges in [('hw::sample', [3, 5]), ('io::sample', [11, 13]), ('sample', [8, 10])]:
            self.assert_limits(src, 'TRIES', edges, proc)
        self.assert_limits(LIB + 'const hw: u32 = 8;\n' + sample('hw::TRIES'), 'hw::TRIES', [3, 5])

    def test_nested_path_and_multiline_reference(self):
        declarations = 'module board::hw { pub const RETRIES: u64 = 2+2; }\n'
        path = 'board :: // retain location\n         hw::RETRIES'
        b = self.assert_limits(declarations + sample(path), path, [3, 5])
        (edit,) = b.describe(next(b.generate(['limit'])))
        self.assertEqual(edit['end'], dict(line=edit['start']['line'] + 1, column=21))
        self.assert_limits(
            declarations + 'module io {use board::hw::RETRIES as R;\npub ' + sample('R') + '}\n',
            'R',
            [3, 5],
        )

    def test_prefix_retry_and_dynamic_for(self):
        src = (
            sample('hw::TRIES')
            .replace('do {', 'do limit hw::TRIES {')
            .replace(' > 6 limit hw::TRIES', ' > 6')
        )
        self.assert_limits(LIB + src, 'hw::TRIES', [3, 5])
        loop = 'proc f(n:u32)->u32 uses[]{let mut total:u32=0; for i in 0..n limit hw::TRIES {total=total+%i;} else return 0;return total;}'
        self.assert_limits(LIB + loop, 'hw::TRIES', [3, 5])

    def test_out_of_range_mutants_are_checked_not_clamped(self):
        for n in (1, 256):
            src = LIB.replace('= 4;', f'= {n};') + sample('hw::TRIES')
            self.assert_limits(src, 'hw::TRIES', [n - 1, n + 1])
        report = analyze(LIB.replace('= 4;', '= 1;') + sample('hw::TRIES'), operators=['limit'])
        self.assertEqual(report['counts']['static_rejected'], 1)
        self.assertEqual(report['mutations'][0]['frontends']['python']['code'], 'E99')

    def test_full_scan_and_replay_qualified(self):
        report = analyze(LIB + sample('hw::TRIES'))
        self.assertEqual(report['status'], 'complete')
        self.assertEqual(len(report['mutations']), 9)
        edits = [item for item in report['mutations'] if item['operator'] == 'limit']
        self.assertEqual(len(edits), 2)
        for item in edits:
            self.assertEqual(item['classification'], 'different')
            self.assertTrue(replay(report, item['id'])['verified'])
        tampered = deepcopy(report)
        bad = next(m for m in tampered['mutations'] if m['id'] == edits[0]['id'])
        bad['edits'][0]['original'] = 'TRIES'
        with self.assertRaises(ValueError):
            replay(tampered, bad['id'])


if __name__ == '__main__':
    unittest.main()
