"""Reproducible cross-checks for saved predicates and their scalar versions."""

from argparse import ArgumentParser
from itertools import product
from random import Random

from model import run
from objectinfo import require
from syntax import AidError
from verification.frontend import OUT
from verification.rust_frontend import Corpus


def arithmetic():
    """Evaluate boundary inputs with a direct mathematical oracle for each pair."""
    common = {
        'n<4': lambda n, d, b: n < 4,
        'n>=4': lambda n, d, b: n >= 4,
        'n in 0..4': lambda n, d, b: 0 <= n < 4,
        'n>0': lambda n, d, b: n > 0,
        'n!=0': lambda n, d, b: n != 0,
        '!(n==0)': lambda n, d, b: n != 0,
        'd!=0': lambda n, d, b: d != 0,
        'd==0': lambda n, d, b: d == 0,
        'd>2': lambda n, d, b: d > 2,
        'd<1': lambda n, d, b: d < 1,
        'b': lambda n, d, b: b,
        '!b': lambda n, d, b: not b,
        'true': lambda n, d, b: True,
        'false': lambda n, d, b: False,
    }
    signed = {
        'n< -1': lambda n, d, b: n < -1,
        'n !in -1..1': lambda n, d, b: n not in (-1, 0),
        'd== -1': lambda n, d, b: d == -1,
        'd!= -1': lambda n, d, b: d != -1,
    }
    unsigned = {'n&1==1': lambda n, d, b: bool(n & 1), 'bits(d,0,1)==1': lambda n, d, b: bool(d & 1)}
    for ty in ('u32', 'u64', 'i32', 'i64'):
        signs = ty[0] == 'i'
        w = int(ty[1:])
        limit = 1 << (w - int(signs))
        lo, hi = (-limit if signs else 0), limit - 1
        values = (lo, -2, -1, 0, 1, 2, 3, 4, hi) if signs else (0, 1, 2, 3, 4, 8, hi)
        head = f'proc f(x:{ty},y:{ty},b:bool)->{ty} uses[]{{let mut n=x;let mut d=y;'
        terms = common | (signed if signs else unsigned)
        corpus = Corpus()
        calls = 0
        for a, b, op, pol in product(terms, terms, ('&&', '||'), ('', '!')):
            for tail in ('x/d', 'd+1', 'd-1'):
                src = head + f'let valid={a} {op} {b};guard {pol}valid else return 7;return {tail};}}'
                try:
                    module = corpus.record(src)
                except AidError as ex:
                    require(ex.code in ('E16', 'E17'), f'unexpected refusal {ex} on {src}')
                    continue
                for args in product(values, values, (False, True)):
                    x, y, _ = args
                    pair = terms[a](*args), terms[b](*args)
                    active = all(pair) if op == '&&' else any(pair)
                    expected = 7
                    if active != bool(pol):
                        if tail == 'x/d':
                            require(y != 0, f'zero divisor {args}: {src}')
                            q = abs(x) // abs(y)
                            expected = -q if (x < 0) != (y < 0) else q
                        else:
                            expected = y + (1 if tail == 'd+1' else -1)
                        require(lo <= expected <= hi, f'overflow {args}: {src}')
                    require(
                        run(module, 'f', list(args))['result'] == expected,
                        f'wrong result for {args}: {src}',
                    )
                    calls += 1
        check(corpus, ty, calls)


def mixed(rng, typed, count):
    """The first pool deliberately mixes operand types. The second keeps operands boolean."""
    head = 'proc f(x:u32,y:u32,b:bool,t:view<u32,4>)->u32 uses[read(t)]{let mut n=x;let mut d=y;'
    words = ['n<4', '4>n', 'n>=4'] if not typed else ['n<4', 'n==0', 'x<4', 'x>1', 'y>=4']
    words += [
        '!(n>=4)',
        'n in 0..4',
        'n !in 0..4',
        'n&4294967292==0',
        'bits(n,2,30)==0',
        'n>1',
        'n==0',
        'n<=8',
        'n==3',
        'n!=0',
        'n<y',
        'd<=4',
        'd>0',
        'd!=0',
        '(d&1)==1',
        'b',
        '!b',
        'true',
        'false',
    ]
    names = ['valid', '!valid', 'step', 'step==true', '!step', '!valid==false', 'b', '!b']
    tails = ['t[n]', 'n+1', 'n-1', '1/d', 't[d]', 't[n]/d', 't[n]/(d&1)']
    if typed:
        names += ['x<4', 'd>0', 'n==0', 'n<4', 'd==0']
        tails += ['t[x]', 'x+1', 'n+d']
    changes = [
        '',
        'n=y;',
        'if b{n=y;}',
        'if b{d=0;}',
        'if b{let k=d;d=k;}',
        'if b{valid=false;}',
        'if b{d=2;}else{d=3;}',
        'valid=!valid;',
        'if !b{return 7;}',
        'guard n<8 else return 7;',
        'if x==x { let k=n; }else{n=8;}',
    ]
    logical = ('&&', '||')
    both = (*logical, '==', '!=')

    def build(pool, depth):
        if depth == 0 or rng.randrange(3) == 0:
            return rng.choice(pool)
        a, b = build(pool, depth - 1), build(pool, depth - 1)
        if rng.randrange(4):
            return f'({a} {rng.choice(logical * 2 if typed else both)} {b})'
        if typed:
            return f'!(({a}) {rng.choice(both)} ({b}))'
        return f'!({a} {rng.choice(logical)} {b})'

    for _ in range(count):
        first = build(words, 2)
        edit = rng.choice(changes)
        guard = build(names, 1)
        second = build(words + ['valid'] * (18 if typed else 12), 2)
        yield (
            head
            + 'let mut valid='
            + first
            + ';'
            + edit
            + 'let step='
            + second
            + ';'
            + f'guard {guard} else return 7;return {rng.choice(tails)};}}'
        )


def branches(seed=513301, scale=1):
    rng = Random(seed)
    probes = (0, 1, 2, 3, 4, 8, 2**32 - 1)
    for typed, count in ((False, 6000), (True, 12000)):
        calls = 0
        corpus = Corpus()
        for src in mixed(rng, typed, count * scale):
            try:
                module = corpus.record(src)
            except AidError as ex:
                require(
                    ex.code in ('E10', 'E12', 'E16', 'E17', 'E24'), f'unexpected diagnostic {ex} on {src}'
                )
                continue
            for x, y, b in product(probes, probes, (False, True)):
                out = run(module, 'f', [x, y, b, [0, 1, 3, 7]])
                require(0 <= out['result'] < 2**32, f'invalid result for {(x, y, b)}: {src}')
                calls += 1
        check(corpus, 'typed' if typed else 'mixed', calls)


def captures():
    """Run a bound and its unsafe inverse through the same materialized conditions."""
    header = 'proc f(n:u32,b:bool,t:loan view<u32,4>)->u32 uses[read(t)]{'
    forms = (
        'return when(@){true->t[n];false->9;};',
        'return when(val ok=@){false->9;true->t[n];};',
        'guard (@)==true else return 9;return t[n];',
        'if false!=(@){return t[n];}return 9;',
        'let keep=@;guard keep else return 9;return t[n];',
    )
    wrappers = (
        '!(@)',
        '(true && (@))',
        '((@) && true)',
        '(false || (@))',
        '((@) || false)',
        '(true != (@))',
        '((@)==false)',
        '((@)!=false)',
    )
    table = [17, 77, 12, 0]
    calls = 0
    corpus = Corpus()
    for relation, path in product(('n<4', 'n>=4'), product(range(10), repeat=3)):
        text, negative, gated = relation, False, False
        for index in path:
            if index < len(wrappers):
                template = wrappers[index]
                negative ^= index in (0, 5, 6)
            else:
                # The gate may suppress a valid access. With b=true it is
                # transparent, so the inverse still has a witness at n=4.
                gated = True
                gate = ('(!b || (@))', '((@) || !b)') if negative else ('(b && (@))', '((@) && b)')
                template = gate[index - len(wrappers)]
            text = template.replace('@', text)
        if negative:
            text = f'!({text})'
        for form in forms:
            src = header + form.replace('@', text) + '}'
            try:
                module = corpus.record(src)
            except AidError as ex:
                require(relation == 'n>=4' and ex.code == 'E24', f'unexpected refusal {ex} on {src}')
                continue
            require(relation == 'n<4', f'missing bounds failure for n=4, b=true: {src}')
            for n, b in product((0, 3, 4, 2**32 - 1), (False, True)):
                outcome = run(module, 'f', [n, b, table])
                active = n < 4 and (b or not gated)
                require(
                    outcome['result'] == (table[n] if active else 9)
                    and len(outcome['events']) == int(active),
                    f'wrong lookup for {(n, b)}: {src}',
                )
                calls += 1
    check(corpus, 'captures', calls)


def check(corpus, label, calls):
    print(f'{label}: {calls} executions, {dict(corpus.codes)}', flush=True)
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus', batch_size=1024)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--stress', action='store_true', help='run the separate 54000-program liveness check')
    if parser.parse_args().stress:
        branches(132701, 3)
    else:
        arithmetic()
        branches()
        captures()
