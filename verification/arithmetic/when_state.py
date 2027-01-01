"""Generate typed predicates with a separate mathematical reference and mutate their inputs."""

from itertools import product
from random import Random

from model import run
from objectinfo import require
from syntax import AidError
from verification.frontend import OUT
from verification.rust_frontend import Corpus

PROBES = (0, 1, 2, 3, 4, 8, 2**32 - 1)
TABLE = [1, 3, 5, 7]
HEADER = 'proc f(x:u32,y:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{let mut n=x;let mut d=y;'
# These expressions are all evaluated before any change, with n=x and d=y.
ATOMS = (
    ('n<4', lambda x, y, b: x < 4),
    ('n==0', lambda x, y, b: x == 0),
    ('d!=0', lambda x, y, b: y != 0),
    ('bits(n,2,30)==0', lambda x, y, b: x < 4),
    ('n&4294967292==0', lambda x, y, b: x < 4),
    ('n in 0..4', lambda x, y, b: x < 4),
    ('n>2', lambda x, y, b: x > 2),
    ('n==d', lambda x, y, b: x == y),
    ('n>d', lambda x, y, b: x > y),
    ('d==0', lambda x, y, b: y == 0),
    ('b', lambda x, y, b: b),
    ('!b', lambda x, y, b: not b),
    ('true', lambda x, y, b: True),
    ('false', lambda x, y, b: False),
    ('when(n){0,1,3->true;else->false;}', lambda x, y, b: x in (0, 1, 3)),
    ('when(n){in 1..4->false;else->true;}', lambda x, y, b: not 1 <= x < 4),
    ('when(d){0->false;else->true;}', lambda x, y, b: y != 0),
)
CHANGES = (('', lambda x, y, b: (x, y)),) * 5 + (
    ('n=y;', lambda x, y, b: (y, y)),
    ('if b{n=y;}', lambda x, y, b: (y if b else x, y)),
    ('d=0;', lambda x, y, b: (x, 0)),
    ('if !b{d=0;}', lambda x, y, b: (x, y if b else 0)),
    ('n=7;', lambda x, y, b: (7, y)),
)
RESULTS = (
    ('t[n]', lambda n, d: TABLE[n]),
    ('n+1', lambda n, d: n + 1),
    ('n-1', lambda n, d: n - 1),
    ('1/d', lambda n, d: 1 // d),
    ('t[n]/d', lambda n, d: TABLE[n] // d),
    ('n+d', lambda n, d: n + d),
)


def expression(rng, depth):
    if not depth or rng.randrange(6) == 0:
        return rng.choice(ATOMS)
    cond, left = expression(rng, depth - 1)
    value, right = expression(rng, depth - 1)
    alias = f'z{depth}'
    # One lexical name per level, reused in unrelated sibling subtrees.
    templates = (
        (f'when({cond}){{true->{value};false->false;}}', lambda *args: left(*args) and right(*args)),
        (f'when{{{cond}->true;else->{value};}}', lambda *args: left(*args) or right(*args)),
        (
            f'when(val {alias}={cond}){{false->false;true->{alias} && ({value});}}',
            lambda *args: left(*args) and right(*args),
        ),
        (
            f'when(!({cond})){{true->false;false->!({value});}}',
            lambda *args: left(*args) and not right(*args),
        ),
        (f'({cond}) && ({value})', lambda *args: left(*args) and right(*args)),
        (f'({cond}) || ({value})', lambda *args: left(*args) or right(*args)),
        (f'!({cond})', lambda *args: not left(*args)),
        (f'when({cond}){{false->!({value});true->{value};}}', lambda *args: left(*args) == right(*args)),
        (f'when(val {alias}={cond}){{true->{alias};else->false;}}', left),
        (
            f'when{{{cond}->false;{value}->false;else->true;}}',
            lambda *args: not (left(*args) or right(*args)),
        ),
        (f'when(val {alias}={cond}){{true->false;else->!{alias};}}', lambda *args: not left(*args)),
        (f'(({cond})==false)', lambda *args: not left(*args)),
    )
    return rng.choice(templates)


def main():
    rng = Random(272701)
    corpus = Corpus()
    calls = 0
    for _ in range(12000):
        expr, flag = expression(rng, 3)
        edit, state = rng.choice(CHANGES)
        tail, value = rng.choice(RESULTS)
        neg = bool(rng.randrange(2))
        test = '!test' if neg else 'test'
        source = HEADER + f'let test={expr};{edit}guard {test} else return 9;return {tail};}}'
        try:
            module = corpus.record(source)
        except AidError as ex:
            require(ex.code in ('E16', 'E17', 'E24'), f'unexpected {ex} on {source}')
            continue
        for args in product(PROBES, PROBES, (False, True)):
            active = flag(*args) != neg
            try:
                want = value(*state(*args)) if active else 9
            except (IndexError, ZeroDivisionError) as ex:
                raise ValueError(f'undefined operation on {args}: {source}') from ex
            result = run(module, 'f', [*args, TABLE])
            require(
                0 <= want < 2**32
                and result['result'] == want
                and len(result['events']) == int(active and 't[n]' in tail),
                f'inconsistent result on {args}: {source}',
            )
            calls += 1
    print(
        f'PASS when state: {len(corpus.cases)} programs, {calls} executions, {dict(corpus.codes)}',
        flush=True,
    )
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus', batch_size=512)


if __name__ == '__main__':
    main()
