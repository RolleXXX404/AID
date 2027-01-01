"""Reproduce the boundary and branch comparison corpus without a solver."""

from itertools import product
from random import Random

from verification.frontend import OUT
from verification.rust_frontend import Corpus

TYPES = ('u32', 'u64', 'i32', 'i64')


def intervals():
    # Keep both malformed and representable boundaries in the corpus.
    bounds = ('0', 'K', '-1', '-K', '1', '-0', '+1', '-2', '-(-1)', '0x0', '0xffffffffffffffff')
    for ty in ('i32', 'i64', 'u32', 'u64'):
        for form in ('const K:T=0;', 'const K:T=1;', 'const K:T=2;', 'const K:T= -1;', 'const K:T= -2;'):
            for a, b, cond in product(bounds, bounds, ('in', '!in')):
                yield form.replace('T', ty) + (
                    f' proc f(x:{ty})->{ty} uses[]{{guard x {cond} {a}..={b} else return 0;return x;}}'
                )


def branches(seed=708, count=5000):
    """Mix two reads, saved words, assignments, early returns and joins."""
    rng = Random(seed)
    choose = rng.choice
    for ty in TYPES:
        w = int(ty[1:])
        floor = -(1 << (w - 1)) if ty[0] == 'i' else 0
        high = (1 << (w - int(ty[0] == 'i'))) - 1
        edges = [floor, floor + 1, 0, 1, 2, 4, high - 1, high, -1, -2]
        constants = list(dict.fromkeys(str(i) for i in edges if floor <= i <= high))
        head = f'record R{{d:{ty};e:{ty};}}proc f(x:{ty},y:{ty},s:edit R)->{ty} uses[read(s),write(s)]{{'
        names = ['x', 'y', 's.d', 's.e', 't', 'v']
        terms = [*constants, 'x & 3', 'x +% 1', 'y -% 2']
        exprs = names + terms

        def guard():
            name = choose(names)
            if rng.random() < 0.25:
                m, n = sorted(rng.sample(constants, 2), key=int)
                return f'{name} {choose(("in", "!in"))} {m}..={n}'
            x, y = name, choose(exprs)
            if rng.random() < 0.25:
                x, y = y, x
            return f'{x} {choose(("==", "!=", "<", "<=", ">", ">="))} {y}'

        for _ in range(count):
            body = f'let t:{ty}={choose(names[:4] + terms)};let mut v:{ty}={choose(names[:5] + terms)};'
            for _ in range(rng.randrange(2, 7)):
                cond = guard()
                mode = rng.randrange(9)
                if mode == 0:
                    body += f'if {cond} {{ v={choose(exprs)}; }} else {{ v={choose(exprs)}; }}'
                elif mode == 1:
                    body += f'v=when{{{cond} -> {choose(exprs)};else -> {choose(exprs)};}};'
                elif mode == 2:
                    body += f'if {cond}{{return 0;}}'
                elif mode == 3:
                    body += f'if {cond}{{ guard {guard()} else return 0;}} else {{guard {guard()} else return 0;}}'
                elif mode == 4:
                    body += f's.e={choose(exprs)};'
                else:
                    body += f'guard {cond} else return 0;'
            x, op, y = choose(names), choose(('+', '-', '/', '%', '<<', '*')), choose(names + constants)
            yield head + body + f'return {x} {op} {y};}}'


def main():
    for source in (intervals, branches):
        corpus = Corpus()
        for text in source():
            corpus.add(text)
        print(source.__name__, dict(corpus.codes), flush=True)
        for profile in ('debug', 'release'):
            corpus.compare(OUT / profile / 'examples/check_corpus', batch_size=1024)


if __name__ == '__main__':
    main()
