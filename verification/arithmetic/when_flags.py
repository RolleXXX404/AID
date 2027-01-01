"""Cross-check boolean when results in guards, names and enclosing choices."""

from itertools import product

from model import run
from objectinfo import require
from syntax import AidError
from verification.frontend import OUT
from verification.rust_frontend import Corpus

VALID = (
    'n<4',
    '4>n',
    '!(n>=4)',
    'n in 0..4',
    'n&4294967292==0',
    'bits(n,2,30)==0',
    'when(n){0,1,2,3->true;else->false;}',
    'when(n){in 0..4->true;else->false;}',
    'when(n){0,3,in 1..3->true;else->false;}',
)
# Each has a witness n=4, b=true, even after any pair of wrappers.
INVALID = (
    'n>=4',
    'n>3',
    'n==4',
    'b',
    'when(n){0,4->true;else->false;}',
    'when(b){true->true;false->n<4;}',
)
FORMS = (
    'let keep=@;guard keep else return 9;return t[n];',
    'guard @ else return 9;return t[n];',
    'return when(@){true->t[n];false->9;};',
    'let mut ok=false;ok=@;if !ok{return 9;}return t[n];',
)
# Each wrapper either transmits the predicate or also requires the gate b.
WRAPPERS = (
    ('when(b){true->@;false->false;}', True),
    ('when {(@)->b;else->false;}', True),
    ('when(val hit#=@){true->hit#;false->false;}', False),
    ('when(!(@)){true->false;false->true;}', False),
    ('!when(b){true->!(@);false->true;}', True),
    ('when{else->@;}', False),
    ('when(val ready#=b){false->false;else->ready# && (@);}', True),
    ('when{true->@;else->false;}', False),
    ('when(@){false->false;else->true;}', False),
    ('when(val key#=(@)){true -> b && key#; else ->false;}', True),
)


def programs():
    header = 'proc f(n:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{'
    for predicate, wrappers in product(VALID + INVALID, product(WRAPPERS, repeat=2)):
        expr, gated = predicate, False
        for depth, (template, gate) in enumerate(wrappers):
            expr = template.replace('#', str(depth)).replace('@', expr)
            gated |= gate
        for form in FORMS:
            yield header + form.replace('@', expr) + '}', predicate in VALID, gated


def main():
    corpus = Corpus()
    calls = 0
    table = [1, 15, 20, 0]
    for source, valid, gated in programs():
        try:
            module = corpus.record(source)
        except AidError as ex:
            require(not valid and ex.code == 'E24', f'unexpected diagnostic {ex} on {source}')
            continue
        require(valid, f'unchecked index at n=4, b=true: {source}')
        for n, b in product((0, 1, 2, 3, 4, 8, 2**32 - 1), (False, True)):
            active = n < 4 and (b or not gated)
            result = run(module, 'f', [n, b, table])
            require(
                result['result'] == (table[n] if active else 9) and len(result['events']) == int(active),
                f'wrong lookup for {(n, b)}: {source}',
            )
            calls += 1
    print(
        f'PASS when flags: {len(corpus.cases)} programs, {calls} lookup checks, {dict(corpus.codes)}',
        flush=True,
    )
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus', batch_size=512)


if __name__ == '__main__':
    main()
