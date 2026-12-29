"""Reachability, order and definedness of proof-only acquire histories."""

from dataclasses import replace
from itertools import product
from pathlib import Path
import re
import unittest
from unittest.mock import patch

from abi import describe
from check import compile_source, compile_with_proofs
from flow import Compute, Graph
from incremental import ObjectSession
from model import run
from specialize import specialize
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
RETRY = (ROOT / 'examples/systems/retry.aid').read_text(encoding='ascii')
INVERTED = RETRY.replace('when current == 0', 'when current != 0')
WEAK = (
    RETRY[: RETRY.index('    ensures')]
    + """    ensures [result == Offer.Sent => published(q) && q[0] == payload,
             result == Offer.Busy => cancelled(q)]"""
    + RETRY[RETRY.index(' {\n    do {') :]
)
OFFER = dict(row=[88], tail=41, next=42)
SAMPLE = (ROOT / 'verification/sample.aid').read_text(encoding='ascii')
SAMPLE_CONTRACT = SAMPLE.replace(
    'uses [acquire(s)] {',
    """uses [acquire(s)]
    ensures [
        reads(s)>=1 && reads(s)<=4,
        reads(s)>1 => observed(s,0)>6,
        reads(s)>2 => observed(s,1)>6,
        reads(s)>3 => observed(s,2)>6,
        observed(s,reads(s)-1)<=6 => result==observed(s,reads(s)-1)+1,
        observed(s,reads(s)-1)>6 => reads(s)==4 && result==7
    ] {""",
)

EARLY = """proc early(s:signal<u32>)->u32 uses[acquire(s)]
    ensures [reads(s)>=1 && reads(s)<=3, result==observed(s,reads(s)-1),
             reads(s)>1 => observed(s,0)==0,
             reads(s)>2 => observed(s,1)==0] {
    let mut x:u32=0;
    do {x=acquire(s);if x==7{return 7;}} when x==0 limit 3 exhausted return 0;
    return x;
}"""

CHOICE = """proc choose(a:signal<u32>,b:signal<u32>)->u32 uses[acquire(a),acquire(b)]
   ensures [
       reads(a)+reads(b)==3,
       observed(a,0)==0 => reads(a)==1 && reads(b)==2 && result==observed(b,0)+%observed(b,1),
       observed(a,0)!=0 => reads(a)==2 && reads(b)==1 && result==observed(a,1)+%observed(b,0)
   ] {
    let x = when(val v=acquire(a)){0 -> acquire(b);else -> acquire(a);};
    return x +% acquire(b);
}"""

MULTI = """proc log_pair(a:signal<u32>,b:signal<u64>, mode:u32)->u32 uses[acquire(a),acquire(b)]
    ensures [mode!=9 || result==observed(a,1), reads(b)>=1,
             mode==9 => reads(b)==1 && reads(a)==2, mode!=9 => reads(b)==2 && reads(a)==1] {
    if mode==9 {let x=acquire(a);} else {let y=acquire(b);}
    let w=acquire(b);
    return acquire(a);
}"""
FAIL_MULTI = MULTI.replace('result==observed(a,1)', 'result!=observed(a,1)')

NESTED = """proc nested(s:signal<u32>)->u32 uses[acquire(s)]
    ensures [reads(s)>=2 && reads(s)<=4, result==observed(s,reads(s)-1),
             reads(s)==2 && observed(s,0)==0 => observed(s,1)==0,
             reads(s)==4 => observed(s,0)==0 && observed(s,1)!=0 && observed(s,2)==0] {
    let mut last:u32=0;
    for i in 0..2 {
        do limit 2 { last=acquire(s); } when last==0 exhausted return 0;
    }
    return last;
}"""

DO_TEST = """proc poll(s:signal<u32>)->u32 uses[acquire(s)]
    ensures [reads(s)>=1 && reads(s)<=4,
             result==1 => reads(s)==4 && observed(s,3)==0,
             result==0 => observed(s,reads(s)-1)!=0] {
    do limit 4 {} when acquire(s)==0 exhausted return 1;
    return 0;
}"""

DYNAMIC = """proc prefix(s:signal<u64>, n:u32)->u64 uses[acquire(s)]
    ensures [n==0 || n>4 => reads(s)==0 && result==0,
             n==1 => reads(s)==1, n==2 => reads(s)==2,
             n==3 => reads(s)==3, n==4 => reads(s)==4,
             reads(s)==0 || result==observed(s,reads(s)-1),
             n>0 && n<=4 => result==observed(s,n-1)] {
    let mut last:u64=0;
    for i in 0..n limit 4 {last=acquire(s);} else return 0;
    return last;
}"""

CALL = """fn small(x:u32)->u32 requires [x<4] ensures [result==x] = x;
proc use_it(s:signal<u32>,t:signal<u32>)->u32 uses[acquire(s),acquire(t)] {
    let x=small(acquire(s));
    return x+%acquire(t);
}"""

MAXIMUM = """proc bounded(s:signal<u32>)->u32 uses[acquire(s)]
    ensures [reads(s)>=1 && reads(s)<=256, result==observed(s,reads(s)-1)] {
    let mut x:u32=0;
    do { x=acquire(s); } when x==0 limit 256 exhausted return 0;
    return x;
}"""


def without_contracts(src):
    # Preserve line and column metadata for comparisons of ABI manifests.
    return re.sub(r'ensures\s*\[.*?\](?=\s*\{)', lambda m: re.sub(r'[^\n]', ' ', m[0]), src, flags=re.S)


def program(claim, body='return acquire(s);', width=32, extra='', effects='acquire(s)'):
    return f'proc f(s:signal<u{width}>{extra})->u{width} uses[{effects}] ensures [{claim}] {{{body}}}'


def interleaved(width):
    """Derive a contract for all 16 choices independently of CFG construction."""
    clauses = []
    for mode in range(16):
        sizes = {'a': 0, 'b': 0}
        words = []
        for i in range(4):
            name = 'a' if mode & (1 << i) else 'b'
            words.append(f'observed({name},{sizes[name]})')
            sizes[name] += 1
        expr = words[0]
        for word in words[1:]:
            expr = f'(({expr} << 3) ^ {word})'
        clauses.append(
            f'(mode & 15)=={mode} => reads(a)=={sizes["a"]} && reads(b)=={sizes["b"]} && result=={expr}'
        )
    return (
        f'proc mix(a:signal<u{width}>, b:signal<u{width}>, mode:u32)->u{width} '
        f'uses[acquire(a),acquire(b)] ensures [{", ".join(clauses)}] {{'
        f'let mut acc:u{width}=0;'
        'for i in 0..4 {if (mode & (1<<i))!=0 {acc=(acc<<3)^acquire(a);}'
        'else {acc=(acc<<3)^acquire(b);}} return acc;}'
    )


def split_prefix(width):
    # The eighth site is on one arm. The other arm supplies a different
    # event at the same local index. The final index is path-dependent.
    return f"""
    module hw {{ pub const LAST:u64=7; }}
    use hw::LAST as K;
    proc choose(a:signal<u{width}>,b:signal<u{width}>,mode:u32,index:u64)->u{width}
        uses [acquire(a),acquire(b)] ensures [
            reads(a)>=9 && reads(a)<=10 && reads(b)==1,
            result==(observed(a,K)^observed(a,reads(a)-1)),
            (mode&1)==0 => before(a,7,b,0),
            (mode&1)!=0 => before(b,0,a,K),
            before(a,6,a,7) && before(a,7,a,8),
            (mode&2)!=0 => before(a,8,a,9),
            index==7 => observed(a,7)==observed(a,index),
            (mode&2)==0 => observed(a,8)==observed(a,reads(a)-1),
            (mode&2)!=0 => observed(a,9)==observed(a,reads(a)-1)
        ] {{
        for i in 0..7 {{let skipped=acquire(a);}}
        let mut v:u{width}=0;
        if (mode&1)==0 {{v=acquire(a);let marker=acquire(b);}}
        else {{let marker=acquire(b);v=acquire(a);}}
        if (mode&2)!=0 {{let extra=acquire(a);}}
        return v^acquire(a);
    }}"""


def all_positions(width, count):
    # Compare each constant projection to a shared dynamic selector on the
    # same arbitrary history. Group the clauses to cap expression depth.
    clauses = [f'reads(s)=={count}']
    for start in range(0, count, 16):
        clauses.append(
            ' && '.join(
                f'(index=={i} => observed(s,{i})==observed(s,index))'
                for i in range(start, min(start + 16, count))
            )
        )
    return (
        f'proc f(s:signal<u{width}>,index:u64)->u{width} uses[acquire(s)]'
        f' ensures [{", ".join(clauses)}] {{let mut x:u{width}=0;'
        f'for i in 0..{count} {{x=acquire(s);}}return x;}}'
    )


def history_cases():
    for width in (32, 64):
        source = split_prefix(width)
        yield source, 'OK'
        for idx in ('6', '9', '10', '4294967303', '18446744073709551615'):
            yield source.replace('observed(a,K)', f'observed(a,{idx})'), 'E72'
        yield source.replace('before(a,7,b,0)', 'before(b,0,a,7)'), 'E72'
        yield source.replace('before(b,0,a,K)', 'before(a,K,b,0)'), 'E72'
        yield source.replace('before(a,8,a,9)', 'before(a,8,a,10)'), 'E72'
        for size in (7, 8, 16):
            yield all_positions(width, size), 'OK'
    inner = """proc inside(s:signal<u32>,t:signal<u32>)->u32 uses[acquire(s),acquire(t)]
        ensures [reads(s)>=1 && reads(s)<=4, reads(t)<=2,
                 reads(t)==0 => reads(s)==2 && result==observed(s,1),
                 result==8 => reads(t)==2 && observed(t,0)==0 && observed(t,1)==0,
                 result==7 => observed(t,reads(t)-1)!=0] {
        do limit 2 {
            do limit 2 {} when acquire(s)==0 exhausted return 0;
        } when acquire(t)==0 exhausted return 8;
        return 7;
    }"""
    yield inner, 'OK'
    yield inner.replace('result==8 => reads(t)==2', 'result==8 => reads(t)==1'), 'E72'
    yield inner.replace('reads(t)==0 => reads(s)==2', 'reads(t)==0 => reads(s)==3'), 'E72'
    yield (
        program(
            'reads(s)==1 || reads(s)==3, result==observed(s,reads(s)-1)',
            'do limit 2 {let v=acquire(s);} when v==0 exhausted return acquire(s);return 0;',
        ),
        'E72',
    )
    yield (
        program(
            'reads(s)<=3, reads(s)==3 => result==observed(s,2)',
            'do limit 2 {let v=acquire(s);} when v==0 exhausted return acquire(s);return 0;',
        ),
        'OK',
    )
    for w in (32, 64):
        src = interleaved(w)
        yield src, 'OK'
        yield src.replace('observed(b,3)', 'observed(b,1)', 1), 'E72'
        yield src.replace('==0 => reads(a)==0', '==0 => reads(a)==1', 1), 'E72'
        yield src.replace('acquire(b);', 'acquire(a);'), 'E72'
    yield 'fn reads(n:u32)->u32=n;proc f(n:u32)->u32 uses[]{return reads(n);}', 'OK'
    scoped = (
        'module m {fn observed(n:u32)->u32=n;pub proc f(s:signal<u32>)->u32 uses[acquire(s)] '
        'ensures [result==observed(s,0)] {return observed(acquire(s));}}'
    )
    yield scoped, 'E72'
    yield scoped.replace('u32=n;', 'u32 ensures [result==n] = n;'), 'OK'
    yield 'proc f(reads:u32,observed:u32)->u32 uses[]{return reads+%observed;}', 'OK'
    yield SAMPLE_CONTRACT, 'OK'
    yield SAMPLE_CONTRACT.replace('x > 6', 'x > 5'), 'E72'
    yield SAMPLE_CONTRACT.replace('return x + 1;', 'return x + 2;'), 'E72'
    yield SAMPLE_CONTRACT.replace('limit 4', 'limit 3'), 'E72'
    yield SAMPLE_CONTRACT.replace('reads(s)-1', 'reads(s)-%1'), 'OK'
    yield SAMPLE_CONTRACT.replace('reads(s)-1', 'reads(s)-2'), 'E72'
    yield 'module sync::queue {pub ' + DO_TEST + '}', 'OK'
    yield 'module sync::queue {pub ' + DO_TEST.replace('==0 exhausted', '!=0 exhausted') + '}', 'E72'
    yield program('result!=0xffff_ffff_ffff_ffff', width=64), 'E72'
    yield program('reads(s)==1 && result==observed(s,0)', width=64, extra=',i:u32'), 'OK'
    yield (
        program('reads(s)==1 && observed(s,0)==result', width=64, extra=',i:u32').replace(
            'reads(s)==1', 'reads(s)==i'
        ),
        'E71',
    )
    yield program('result==observed(s,observed(s,0)&0)'), 'OK'
    yield program('result==observed(s,observed(s,0))'), 'E72'
    yield (
        program(
            'reads(s)==1 && result==observed(s,0)', 'return when(val z=acquire(s)){0 -> 0;else -> z;};'
        ),
        'OK',
    )
    yield (
        program(
            'reads(s)==1 && result==observed(s,0)', 'return when {acquire(s)==0 -> 0;else -> acquire(s);};'
        ),
        'E72',
    )
    yield (
        program('observed(s,0)==0 => reads(s)==1', 'return when {acquire(s)==0 -> 0;else -> acquire(s);};'),
        'OK',
    )
    yield program('reads(s)==0 || result==observed(s,0)', 'for i in 0..0{let t=acquire(s);}return 0;'), 'OK'
    yield program('reads(s)==0 && result==0', 'for i in 0..0{let t=acquire(s);}return 0;'), 'OK'
    yield program('reads(s)==1', 'let x=acquire(s);let y=acquire(s);return y;'), 'E72'
    yield (
        program('observed(s,0)==result', 'return acquire(s);').replace('observed(s,0)', 'observed(s,1)'),
        'E72',
    )
    for src in (RETRY, WEAK, EARLY, CHOICE, MULTI, NESTED, DO_TEST, DYNAMIC, MAXIMUM):
        yield src, 'OK'
    yield WEAK.replace('when current == 0', 'when current != 0'), 'OK'
    yield INVERTED, 'E72'
    yield FAIL_MULTI, 'E72'
    yield CALL, 'E76'
    yield MULTI.replace('reads(b)==1', 'reads(b)==2'), 'E72'
    yield NESTED.replace('observed(s,2)==0', 'observed(s,2)!=0'), 'E72'
    yield EARLY.replace('if x==7{return 7;}', 'if x==7{return 1;}'), 'E72'
    yield DYNAMIC.replace('observed(s,n-1)', 'observed(s,n)'), 'E72'
    yield CHOICE.replace('observed(b,0)+%observed(b,1)', 'observed(b,0)+%observed(b,0)'), 'E72'
    yield CHOICE.replace('observed(a,1)', 'observed(a,0)'), 'E72'
    yield DO_TEST.replace('acquire(s)==0', 'acquire(s)!=0'), 'E72'
    yield RETRY.replace('limit TRIES', 'limit 3'), 'E72'
    yield RETRY.replace('stage q[0] = payload;', 'stage q[0] = 0;'), 'E72'
    yield (
        RETRY.replace(
            'let current = acquire(ready);', 'let current = acquire(ready);let extra=acquire(ready);'
        ),
        'E72',
    )
    yield RETRY.replace('let current = acquire(ready);', 'let current:u32=1;'), 'E72'
    yield RETRY.replace('observed(ready, i - 1) == 0', 'observed(ready, i) == 0'), 'E72'
    explicit = (ROOT / 'verification/lab/RetryEnumerated.aid').read_text(encoding='ascii')
    yield explicit.replace('observed(ready, 2) == 0', 'observed(ready, 3) == 0'), 'E72'
    yield program('reads(s)==0', 'return 0;', effects=''), 'OK'
    yield program('observed(s,0)==0', 'return 0;', effects=''), 'E72'
    yield program('reads(s)==0 || observed(s,0)==0', 'return 0;', effects=''), 'OK'
    yield program('reads(s)>0 => observed(s,reads(s)-1)==0', 'return 0;', effects=''), 'OK'
    yield program('!(reads(s)>0 && observed(s,0)==0)', 'return 0;', effects=''), 'OK'
    yield program('observed(s,reads(s)-1)==0 || reads(s)==0', 'return 0;', effects=''), 'E72'
    yield program('reads(s)==1', 'return 0;', effects=''), 'E72'
    yield program('reads(s)==0', 'return reads(s);', effects=''), 'E70'
    yield program('reads(s)==1', 'return observed(s,0);'), 'E70'
    yield program('reads(s)==1').replace('reads(s)==1', 'old(observed(s,0))==0'), 'E70'
    yield 'fn g(x:u32)->u32 requires [reads(x)==0] = x;', 'E75'
    yield 'fn g(x:u32)->u32 requires [observed(x,0)==0] = x;', 'E75'
    yield program('reads(s)==1', 'return 0;', effects='').replace('signal<u32>', 'view<u32,1>'), 'E70'
    yield program('observed(s,0)==1', 'return 0;', effects='').replace('signal<u32>', 'u32'), 'E70'
    yield program('observed(s, i)==0', extra=',i:u64'), 'E72'
    yield program('i==0 => result==observed(s,i)', extra=',i:u64'), 'OK'
    yield program('observed(s, 0x100000000)==result'), 'E72'
    yield program('observed(s,0xffffffffffffffff)==result'), 'E72'
    yield program('observed(s,0+1)==result'), 'E72'
    yield 'value class Index(u32) in 0..4;' + program('observed(s, Index(0))==result'), 'E71'
    yield 'value class Lane(u32) in 0..4;' + program('observed(s,0) is Lane => result<4'), 'OK'
    yield (
        program(
            'i<2 => result==observed(s,i)',
            'let a=acquire(s);let b=acquire(s);if i==0{return a;}return b;',
            extra=',i:u32',
        ),
        'OK',
    )
    yield (
        program(
            'reads(s)==1 && observed(s,0)==result', 'for i in 0..0{let t=acquire(s);}return acquire(s);'
        ),
        'OK',
    )
    yield program('reads(s)==1 && result==observed(s,0)', 'let x=acquire(s);let y=x;return y;'), 'OK'
    yield (
        program('reads(s)==2 && result==observed(s,0)-%observed(s,1)', 'return acquire(s)-%acquire(s);'),
        'OK',
    )
    yield (
        program('reads(s)==2 && result==observed(s,1)-%observed(s,0)', 'return acquire(s)-%acquire(s);'),
        'E72',
    )
    yield (
        program(
            'observed(s,0)==0 => observed(s,1)==result',
            'guard acquire(s)==0 else return 0;return acquire(s);',
        ),
        'OK',
    )
    yield program('reads(s)==2 || result==0', 'guard acquire(s)==0 else return 0;return acquire(s);'), 'OK'
    yield (
        program(
            'reads(s)==1 => result==observed(s,0)',
            'let x=acquire(s);let y=add_checked(x,1) else return x;return acquire(s);',
        ),
        'OK',
    )
    yield (
        program(
            'reads(s)==2 && result==observed(s,1)',
            'let x=acquire(s);let y=add_checked(x,1) else return acquire(s);return acquire(s);',
        ),
        'OK',
    )
    for w in (32, 64):
        for claim, code in [
            ('reads(s)==1', 'OK'),
            ('reads(s)==0', 'E72'),
            ('observed(s,0)==result', 'OK'),
            ('observed(s,reads(s)-1)==result', 'OK'),
            ('observed(s,reads(s)-%1)==result', 'OK'),
            ('observed(s,reads(s))==0', 'E72'),
            ('observed(s,1)==observed(s,1)', 'E72'),
            ('observed(s,0)==0 || observed(s,0)!=0', 'OK'),
            ('observed(s,1)==0 || observed(s,0)!=0', 'E72'),
            ('observed(s,1-2)==result', 'E72'),
            ('observed(s, reads(s)==0)==0', 'E71'),
            ('reads(s)', 'E71'),
            ('observed(s,0)', 'E71'),
            ('observed(missing,0)==0', 'E70'),
            ('reads(missing)==1', 'E70'),
            ('observed(s,acquire(s))==0', 'E70'),
            ('reads(s,1)==1', 'E02'),
            ('observed(s)==1', 'E02'),
            ('observed(s,)==1', 'E03'),
            ('reads()==1', 'E03'),
        ]:
            yield program(claim, width=w), code
        yield (
            program('result==observed(s,0)', width=w)
            .replace(f'->u{w}', f'->u{96 - w}')
            .replace('return acquire(s);', 'let x=acquire(s);return 0;'),
            'E71',
        )
        yield (
            program('result==observed(s,reads(s)-1)', width=w, body='let x=acquire(s);return acquire(s);'),
            'OK',
        )
        yield program('result==observed(s,reads(s)-1)', width=w, body='let x=acquire(s);return x;'), 'OK'
        yield (
            program(
                'reads(s)==1 && result==observed(s,0)',
                width=w,
                body='for i in 0..acquire(s) limit 0 {} else return 0;return 0;',
            ),
            'E72',
        )


def rejected(src, code='E72'):
    try:
        compile_source(src)
    except AidError as ex:
        if ex.code == code:
            return ex
        raise
    raise AssertionError(f'expected {code} for {src}')


class HistoryTests(unittest.TestCase):
    def test_constant_projection_keeps_the_other_arm_and_the_variable_suffix(self):
        for width in (32, 64):
            source = split_prefix(width)
            module = compile_source(source)
            self.assertEqual(module.ir, compile_source(without_contracts(source)).ir)
            for mode in range(4):
                args = [dict(reads=list(range(10))), dict(reads=[123]), mode, 7]
                result = run(module, 'choose', args)
                self.assertEqual(result['result'], 7 ^ (9 if mode & 2 else 8))
                reads = [event[1] for event in result['events'] if event[0] == 'acquire']
                self.assertEqual(reads[7:9], ['b', 'a'] if mode & 1 else ['a', 'b'])
            for idx in ('10', '4294967303', '18446744073709551615'):
                failed = rejected(source.replace('observed(a,K)', f'observed(a,{idx})'))
                self.assertEqual(failed.counterexample['cause'], 'undefined')

    def test_long_literal_prefix_retains_general_dynamic_selection(self):
        for width in (32, 64):
            for size in (7, 8, 16):
                source = all_positions(width, size)
                _, (proof,) = compile_with_proofs(source)
                self.assertEqual(proof.query.count('; aid: indexed history\n'), int(size >= 8))
                self.assertEqual(
                    proof.query.count('(check-sat-using qfbv)'), proof.conditions if size >= 8 else 0
                )
                # One reachability/position check per candidate, plus one
                # full selector over the same sites for the dynamic index.
                per_index = size if size < 8 else 1
                self.assertEqual(proof.query.count('(ite (and (= live'), size * (1 + per_index))
                bad = source.replace('observed(s,1)==', 'observed(s,0)==')
                self.assertEqual(rejected(bad).counterexample['cause'], 'false')

    def test_examples(self):
        for i, (src, code) in enumerate(history_cases()):
            with self.subTest(case=i, program=src):
                try:
                    compile_source(src)
                except AidError as ex:
                    self.assertEqual(ex.code, code, ex)
                else:
                    self.assertEqual(code, 'OK')

    def test_original_gap_and_replay(self):
        old = compile_source(WEAK.replace('when current == 0', 'when current != 0'))
        out = run(old, 'try_offer', [OFFER, {'reads': [0, 0, 0, 0]}, 7])
        self.assertEqual(out['variant'], 'Offer.Sent')
        self.assertEqual(out['events'], [['acquire', 'ready'], ['write', 'q', 0], ['release', 'q', 42]])
        failure = rejected(INVERTED).counterexample
        words = list(map(int, failure['observations']['ready']))
        self.assertEqual(words, [0])
        self.assertEqual(failure['acquire_order'], ['ready'] * len(words))
        out = run(old, 'try_offer', [OFFER, {'reads': words}, int(failure['inputs']['payload'])])
        self.assertEqual(str(out['result']), failure['result'])
        self.assertEqual(out['variant'], 'Offer.Sent')

    def test_undefined_index_respects_laziness(self):
        for claim, body in [
            ('observed(s,1)==0', 'return acquire(s);'),
            ('observed(s,reads(s)-1)==0', 'return 0;'),
            ('observed(s,1-2)==0', 'return acquire(s);'),
            ('observed(s,0x100000000)==result', 'return acquire(s);'),
        ]:
            model = rejected(program(claim, body)).counterexample
            self.assertEqual(model['cause'], 'undefined')
            self.assertEqual(len(model['observations']['s']), int('acquire' in body))

    def test_replay_exact_path_and_signal_order(self):
        model = rejected(FAIL_MULTI).counterexample
        self.assertEqual(model['acquire_order'], ['a', 'b', 'a'])
        self.assertEqual(model['inputs']['mode'], '9')
        values = {k: {'reads': list(map(int, words))} for k, words in model['observations'].items()}
        out = run(compile_source(MULTI), 'log_pair', [values['a'], values['b'], 9])
        self.assertEqual(str(out['result']), model['result'])
        self.assertEqual([x[1] for x in out['events']], model['acquire_order'])
        self.assertEqual(sum(name.startswith('acquire(') for name in model['inputs']), 3)

    def test_precondition_witness_stops_at_the_call(self):
        witness = rejected(CALL, 'E76').counterexample
        self.assertEqual(witness['acquire_order'], ['s'])
        self.assertEqual(witness['observations']['s'], [witness['arguments']['x']])
        self.assertEqual(witness['observations']['t'], [])
        self.assertNotIn('result', witness)

    def test_explicit_and_implicit_last_index_agree(self):
        self.assertEqual(compile_source(SAMPLE).ir, compile_source(SAMPLE_CONTRACT).ir)
        contract = SAMPLE_CONTRACT.replace(
            'reads(s)>=1', 'observed(s,reads(s)-1)==observed(s,reads(s)-%1) && reads(s)>=1'
        )
        self.assertEqual(compile_source(SAMPLE).ir, compile_source(contract).ir)
        self.assertEqual(
            compile_source(DYNAMIC).ir, compile_source(DYNAMIC.replace('reads(s)-1', 'reads(s)-%1')).ir
        )
        self.assertIn('prefix__n_2', compile_source(specialize(DYNAMIC, 'n', 2)).ir)

    def test_dynamic_ranks_on_paths(self):
        m = compile_source(NESTED)
        for readings in product((0, 1, 7), repeat=4):
            used = 0
            for _ in range(2):
                k = readings[used]
                used += 1
                if k == 0:
                    k = readings[used]
                    used += 1
                if k == 0:
                    break
            out = run(m, 'nested', [{'reads': list(readings[:used])}])
            self.assertEqual(out['result'], k)
            self.assertEqual(out['events'], [['acquire', 's']] * used)

    def test_interleaved_signal_histories(self):
        for width in (32, 64):
            m = compile_source(interleaved(width))
            for mode in range(16):
                order = ['a' if mode & (1 << i) else 'b' for i in range(4)]
                data = {'a': [1, 2, 3, 4], 'b': [2**width - 1, 8, 9, 10]}
                out = run(m, 'mix', [{'reads': data['a']}, {'reads': data['b']}, mode])
                self.assertEqual(out['events'], [['acquire', s] for s in order])
                expected = 0
                for s in order:
                    expected = ((expected << 3) ^ data[s].pop(0)) & (2**width - 1)
                self.assertEqual(out['result'], expected)

    def test_validation_cannot_rely_on_an_old_proof(self):
        m = compile_source(RETRY)
        blocks = list(m.graphs['try_offer'].blocks)
        first = blocks[0]
        changed = tuple(
            replace(i, op='!=') if isinstance(i, Compute) and i.op == '==' else i
            for i in first.instructions
        )
        self.assertNotEqual(first.instructions, changed)
        blocks[0] = replace(first, instructions=changed)
        m.graphs['try_offer'] = Graph(tuple(blocks))
        with self.assertRaises(AidError) as err:
            _ = m.ir
        self.assertEqual(err.exception.code, 'E72')

    def test_equal_ir_cache_cannot_bypass_a_claim(self):
        cache = ObjectSession()
        plain = cache.compile(without_contracts(RETRY)).data
        self.assertEqual(cache.compile(RETRY).data, plain)
        bad = RETRY.replace('reads(ready) <= TRIES', 'reads(ready) < TRIES')
        with self.assertRaises(AidError) as err:
            cache.compile(bad)
        self.assertEqual(err.exception.code, 'E72')
        self.assertEqual(len(err.exception.counterexample['observations']['ready']), 4)
        self.assertEqual(cache.compile(RETRY).data, plain)

    def test_metadata_specialization_and_no_runtime_checks(self):
        m, proofs = compile_with_proofs(RETRY)
        self.assertEqual(proofs[0].conditions, 6)
        self.assertEqual(m.ir, compile_source(without_contracts(RETRY)).ir)
        self.assertEqual(m.ir, compile_source(WEAK).ir)
        self.assertEqual(m.ir.count('load atomic'), 4)
        self.assertNotIn('alloca', m.ir)
        self.assertNotIn('@observed', m.ir)
        self.assertNotIn('@reads', m.ir)
        info = describe(m)['procedures'][0]
        self.assertIn('observed(ready, (reads(ready) - 1))', info['ensures'][1])
        fixed = specialize(RETRY, 'payload', 9, proc='try_offer')
        self.assertIn('observed(ready, (reads(ready) - 1))', fixed)
        self.assertIn('try_offer__payload_9', compile_source(fixed).ir)
        for proof in proofs:
            self.assertIn('(set-logic QF_BV)', proof.query)
            self.assertNotRegex(proof.query, r'\((forall|exists|Array)\b')

    def test_malformed_acquire_flags_fail_closed(self):
        def wrong_flag(program, count, names):
            return 0, {name: int(name in ('coverage', 'd0')) if name != 'live1' else 2 for name in names}

        with patch('solver_bridge.solve', side_effect=wrong_flag):
            with self.assertRaises(AidError) as fail:
                compile_source(program('reads(s)==1'))
        self.assertEqual(fail.exception.code, 'E74')
