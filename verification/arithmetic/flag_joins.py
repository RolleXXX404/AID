"""Exercise saved flag alternatives with an independent truth table and mutable indices."""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

from model import run
from objectinfo import require
from syntax import AidError
from verification.arithmetic.flag_cost import BEFORE_JOINS
from verification.arithmetic.flag_objects import baseline
from verification.frontend import OUT
from verification.rust_frontend import Corpus

TABLE = [101, 202, 303, 404]
HEAD = """proc f(x:u32,y:u32,b:bool,c:bool,t:loan view<u32,4>)->u32 uses[read(t)]{
    let mut i=x;let safe=i<4;let permitted=safe && b;
    let excluded=!safe;let disabled=false;let second=y<4;"""
VALUES = (
    ('false', lambda x, y, b: False),
    ('true', lambda x, y, b: True),
    ('b', lambda x, y, b: b),
    ('safe', lambda x, y, b: x < 4),
    ('!safe', lambda x, y, b: x >= 4),
    ('permitted', lambda x, y, b: x < 4 and b),
    ('excluded || b', lambda x, y, b: x >= 4 or b),
    ('second', lambda x, y, b: y < 4),
    ('second && safe', lambda x, y, b: y < 4 and x < 4),
    ('!permitted', lambda x, y, b: x >= 4 or not b),
    ('disabled && safe', lambda x, y, b: False),
    ('safe || b', lambda x, y, b: x < 4 or b),
    ('when(b){true->safe;else->false;}', lambda x, y, b: b and x < 4),
    ('when(b){true->safe;else->second;}', lambda x, y, b: x < 4 if b else y < 4),
)
JOINS = (
    ('let ok=when(c){true->l;else->r;};', lambda l, r, c: l if c else r, False),
    ('let mut ok=r;if c{ok=l;}', lambda l, r, c: l if c else r, False),
    ('let mut ok=false;if c{ok=l;}else{ok=r;}', lambda l, r, c: l if c else r, False),
    ('let mut ok=l;if c{i=y;ok=r;}', lambda l, r, c: r if c else l, True),
    ('let ok=l||r;', lambda l, r, c: l or r, False),
    ('let ok=l&&r;', lambda l, r, c: l and r, False),
)


def compare_before(corpus):
    # Check every transition in the archived frontend's own import context.
    # A previous success must preserve all IR bytes. For a refusal retained
    # by the candidate, compare both the diagnostic and its location.
    worker = """
import json,sys
from hashlib import sha256
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from verification.rust_frontend import Corpus
from objectinfo import require
old = Corpus()
added = 0
for source, code, digest in json.load(sys.stdin):
    old.add(source)
    _, _, prior, ir = old.cases[-1]
    if prior.startswith('E24 ') and code == 'OK':
        added += 1
    else:
        require(prior == code and sha256(ir).hexdigest() == digest, f'unexpected change: {source}')
old.compare(Path(sys.argv[2]), batch_size=256)
require(added > 0, 'no additional proofs')
print(f'PASS previous {dict(old.codes)}, {added} E24 -> OK, all other decisions unchanged')
"""
    data = [(src, code, sha256(ir).hexdigest()) for _, src, code, ir in corpus.cases]
    with TemporaryDirectory(prefix='aid-old-flags-') as name:
        binary = baseline(Path(name), revision=BEFORE_JOINS)
        subprocess.run(
            [sys.executable, '-I', '-B', '-c', worker, name, binary],
            cwd=name,
            input=json.dumps(data).encode(),
            check=True,
            timeout=600,
        )


def nested(seed):
    """Include nested shortcut joins, contradictory guards and changed subjects."""
    rng = Random(seed)
    head = """proc f(x:u32,y:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{
        let mut n=x;let mut d=y;let s=n<4;let c=d!=0;let a=s&&b;
        let z=!s;let off=false;let bad=n>3;let fresh=y<4;"""
    tails = ['t[n]', 'n+1', 'n-1', '1/d', 't[n]/d', 't[d]', 'n+5']
    words = [
        's',
        'c',
        'a',
        'z',
        'off',
        'bad',
        'fresh',
        'false',
        'true',
        'b',
        'n<4',
        'n>1',
        'n==0',
        'd!=0',
        'n&4294967292==0',
        'n in 0..4',
        'n !in 0..4',
        'n>=4',
    ]
    changes = [
        '',
        '',
        '',
        'if b{n=y;}',
        'if b{d=0;}',
        'if b{l=false;}',
        'if b{r=l;}',
        'if b{l=r;}',
        'if b{r=!l;}',
        'if b{r=s;}',
        'if b{r=a;}',
        'if b{r=n<4;}',
        'l=false;',
        'if b{n=y;l=false;}',
        'if b{l=a;}else{l=s;}',
    ]
    guards = [
        'ok',
        'ok',
        '!ok',
        '!ok',
        '!ok&&ok',
        'ok&&!ok',
        '!ok||!ok',
        'ok||ok',
        'when(b){true->l;else->r;}',
        'ok && c',
        'c && ok',
        '!ok && s',
        '!s && ok',
        '!s && !ok',
    ]

    def expression(pool, depth):
        if not depth or not rng.randrange(3):
            return rng.choice(pool)
        a = expression(pool, depth - 1)
        b = expression(pool, depth - 1)
        return rng.choice(
            (
                f'({a} && {b})',
                f'({a} || {b})',
                f'(!({a}) && !({b}))',
                f'(!({a}) || !({b}))',
                f'when(b){{true->{a};else->{b};}}',
                f'when(!({a})){{true->false;else->{b};}}',
                f'when(val slot{depth}={a}){{true->slot{depth};else->{b};}}',
                f'!({a})',
                f'({a})==false',
            )
        )

    for _ in range(18000):
        left, right = expression(words, 2), expression(words + ['l'] * 3, 2)
        change = rng.choice(changes)
        flag = expression(words + ['l', 'r'] * 14, 2)
        result, condition = rng.choice(tails), rng.choice(guards)
        yield (
            head + f'let mut l={left};let mut r={right};{change}let ok={flag};'
            f'guard {condition} else return 9;return {result};}}'
        )


def stress():
    probes = (0, 1, 2, 3, 4, 2**32 - 1)
    for seed in (170044, 990751):
        calls = 0
        corpus = Corpus()
        for source in nested(seed):
            try:
                module = corpus.record(source)
            except AidError as ex:
                require(ex.code in ('E16', 'E17', 'E24'), f'unexpected {ex}: {source}')
                continue
            for x, y, b in product(probes, probes, (False, True)):
                response = run(module, 'f', [x, y, b, TABLE])
                require(0 <= response['result'] < 2**32, f'invalid result: {source}')
                calls += 1
        print(f'PASS nested seed {seed}, {dict(corpus.codes)}, {calls} calls', flush=True)
        corpus.compare_pair(*(OUT / profile / 'examples/check_corpus' for profile in ('debug', 'release')))


def main(compare):
    corpus = Corpus()
    calls = taken = 0
    inputs = tuple(product((0, 3, 4, 2**32 - 1), (2, 4, 2**32 - 1), (False, True), (False, True)))
    for (a, left), (b, right) in product(VALUES, repeat=2):
        prefix = HEAD + f'let l={a};let r={b};'
        for (body, select, changed), invert, edit in product(
            JOINS, (False, True), ('', 'i=y;', 'if b{i=y;}')
        ):
            guard = '!ok' if invert else 'ok'
            source = prefix + body + edit + f'guard {guard} else return 9;return t[i];}}'
            try:
                module = corpus.record(source)
            except AidError as ex:
                require(ex.code == 'E24', f'unexpected diagnostic {ex} on {source}')
                continue
            for x, y, flag, choice in inputs:
                bit = select(left(x, y, flag), right(x, y, flag), choice)
                index = y if (changed and choice) or edit == 'i=y;' or (edit and flag) else x
                load = bit != invert
                require(not load or index < 4, f'unsafe acceptance: {source}, {x} {y} {flag} {choice}')
                response = run(module, 'f', [x, y, flag, choice, TABLE])
                require(response['result'] == (TABLE[index] if load else 9), f'wrong result: {source}')
                require(len(response['events']) == int(load), 'wrong number of table reads')
                calls += 1
                taken += int(load)
    require(taken and corpus.codes['E24'] and calls == len(inputs) * corpus.codes['OK'], 'missing cases')
    print(
        f'PASS {len(corpus.cases)} programs {dict(corpus.codes)}, {calls} calls, {taken} reads', flush=True
    )
    corpus.compare_pair(*(OUT / profile / 'examples/check_corpus' for profile in ('debug', 'release')))
    if compare:
        compare_before(corpus)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--compare', action='store_true', help=f'also build local {BEFORE_JOINS[:7]}')
    mode.add_argument('--stress', action='store_true', help='run 36000 nested flag programs instead')
    args = parser.parse_args()
    if args.stress:
        stress()
    else:
        main(args.compare)
