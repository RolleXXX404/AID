"""Static precision imports must not substitute fields, variables or other modules."""

from pathlib import Path
import unittest
from abi import describe
from bundle import generate
from check import compile_source
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = (ROOT / 'examples/arithmetic/precision.aid').read_text('ascii')
MIXED = """module fast {
    use f32 as R;
    pub proc sample(x:R)->R uses[fp]{return x;}
}
module wide {
    use double as R;
    pub proc sample(x:R)->R uses[fp]{return x;}
}"""


def variant(precision):
    return (ROOT / 'library/precision' / f'{precision}.aid').read_text('ascii') + '\n' + TEMPLATE


def cases():
    yield MIXED, 'OK'
    prefix = 'module t {pub enum Tag:u32 { A=1; }}'
    for imports in ('use f32 as R; use t::Tag as f32;', 'use t::Tag as f32; use f32 as R;'):
        yield prefix + imports + 'proc f(x:R)->R uses[fp]{return x;}', 'E87'
    yield 'module t { enum f64:u32{A=0;} use double as R; pub proc f(x:R)->R uses[fp]{return x;} }', 'E87'
    yield 'use f32 as R; proc f(x:R)->R uses[fp]{return later(x);} fn later(x:R)->R uses[fp]=x;', 'E78'
    yield 'use f32 as R; proc f(x:R)->R uses[fp]{return x;} fn later(x:R)->R uses[fp]=x;', 'OK'
    for family in ('f32', 'f64', 'float', 'double'):
        link = f'use {family} as R;'
        identity = 'proc f(x:R)->R uses[fp]{return x;}'
        yield link + identity, 'OK'
        yield link + 'proc f(x:double)->R uses[fp]{return R(x);}', 'OK'
        yield link + 'proc f(x:loan view<R,2>)->R uses[fp,read(x)]{return x[1];}', 'OK'
        yield link + 'record V{R:R;}proc f(v:V)->R uses[fp,read(v)]{return v.R;}', 'OK'
        yield (
            link + 'const N:R=0.125;fn half(x:R)->R uses[fp]=x*0.5;proc f()->R uses[fp]{return half(N);}',
            'OK',
        )
        yield link + 'proc f(x:u32)->R uses[fp]{let z:R=when{x==0 -> 1.25;else -> 0.125;};return z;}', 'OK'
        yield link + identity.replace('uses[fp]', 'uses[]'), 'E18'
        yield link + identity.replace('return x;', 'let R=x;return R;'), 'E87'
        yield link + identity.replace('return x;', 'return R;'), 'E87'
        yield link + 'const R: u32=3;' + identity, 'E87'
        yield link + 'use f64 as R;' + identity, 'E87'
        yield f'use {family};' + identity, 'E85'
    for name in (
        'i32',
        'i64',
        'long',
        'int',
        'f32',
        'double',
        'fp',
        'sqrt',
        'fits_i64',
        'unwritten',
        'result',
        'is_nan',
    ):
        yield f'use float as {name};proc f()->u32 uses[]{{return 0;}}', 'E87'
    yield 'use f32 as Real; enum f32:u32 { A=1; } proc f(v:Real)->Real uses[fp]{return v;}', 'E87'
    yield 'use long as Real; proc f(v:Real)->Real uses[]{return v;}', 'E85'
    yield (
        'module foo{pub fn pick(x:f32)->f32 uses[fp]=x;} use foo::pick as R;use f32 as R;proc f()->u32 uses[]{return 0;}',
        'E87',
    )
    yield (
        'module foo{pub fn pick(x:f32)->f32 uses[fp]=x;} use f32 as R;use foo::pick as R;proc f()->u32 uses[]{return 0;}',
        'E87',
    )
    yield 'use f32 as R;proc f(x:f32)->R uses[fp]{return 1e-110;}', 'E10'
    yield 'use f64 as R;proc f(x:f32)->R uses[fp]{return 1e-110;}', 'OK'
    yield 'use f32 as R;proc f(x:f32)->R uses[fp] ensures[result==x]{return x;}', 'E72'
    yield 'use f64 as R;proc f(x:f64)->R uses[fp] ensures[result==x]{return x;}', 'E72'
    for precision in ('f32', 'f64'):
        yield variant(precision), 'OK'
        yield (
            variant(precision).replace('return x * HALF;', 'return time;'),
            'E55' if precision == 'f32' else 'OK',
        )


class PrecisionTests(unittest.TestCase):
    def test_selecting_a_type_cannot_hoist_a_helper(self):
        body = (
            'proc first(x:R)->R uses[fp]{return x;}'
            'fn later(x:R)->R uses[fp]=x;'
            'proc last(x:R)->R uses[fp]{return later(x);}'
        )
        for width in ('f32', 'f64'):
            selected = f'use {width} as R;' + body
            plain = body.replace(':R', ':' + width).replace('->R', '->' + width)
            self.assertEqual(compile_source(selected).ir, compile_source(plain).ir)
            for source in (selected, plain):
                with self.assertRaises(AidError) as err:
                    compile_source(source.replace('return x;', 'return later(x);'))
                self.assertEqual(err.exception.code, 'E78')

    def test_decisions(self):
        for text, expected in cases():
            with self.subTest(program=text):
                try:
                    compile_source(text)
                except AidError as ex:
                    self.assertEqual(ex.code, expected, str(ex))
                else:
                    self.assertEqual(expected, 'OK')

    def test_abi_mixed_precision_and_fixed_time(self):
        source32 = variant('f32')
        source64 = variant('f64')
        values = [1.0000000596046448, 1.0000000000000002, {'level': 42.0, 'time': 0.0}]
        for width, src in ((32, source32), (64, source64)):
            m = compile_source(src)
            description = describe(m)
            physical = description['records'][0]['fields']
            self.assertEqual(
                [(i['type'], i['bytes']) for i in physical], [(f'f{width}', width // 8), ('f64', 8)]
            )
            sample = run(m, 'save_sample', values)['objects']['out']
            self.assertEqual(sample['time'], values[1])
            self.assertEqual(sample['level'], values[0] if width == 64 else 1.0)
            wrong = source32 if width == 64 else source64
            with self.assertRaises(ValueError):
                generate(m, wrong.encode(), 2, False)
        m = compile_source(MIXED)
        self.assertEqual([p['result']['type'] for p in describe(m)['procedures']], ['f32', 'f64'])

    def test_no_rewrite_of_comments_or_members(self):
        text = '// R, Real, double\nuse f32 as R;record P{R:R; Real:double;}proc f(v:P)->R uses[fp,read(v)]{return v.R;}'
        m = compile_source(text)
        files, _ = generate(m, text.encode(), 2, False)
        self.assertEqual(files['source.aid'], text.encode())
        self.assertEqual([f['name'] for f in describe(m)['records'][0]['fields']], ['R', 'Real'])
        self.assertEqual(run(m, 'f', [{'R': 1.25, 'Real': 3.5}])['result'], 1.25)
