"""Compare lazy AID tests against independent event sequences and AArch64 code."""

from itertools import product

from aidllvm import emit
from check import compile_source
from loopir import POLICIES
from model import run
from objectinfo import require
from verification.frontend import ROOT, OUT, checked_ir
from verification.loops.history import compare, negative
from verification.publication import instructions
from verification.rust_frontend import Corpus

SOURCE = (ROOT / 'examples/systems/short_circuit.aid').read_text(encoding='ascii')
LAST = (1 << 32) - 1


def histories(both):
    """Collapse unused tails. Record order from the protocol, not the tested AST."""
    seen = set()
    for words in product((0, 1, LAST), repeat=8):
        lhs, rhs = words[:4], words[4:]
        events = []
        j = 0
        for i, x in enumerate(lhs, 1):
            events.append(('acquire', 'a'))
            success = x != 0
            if success == both:
                events.append(('acquire', 'b'))
                success = rhs[j] != 0
                j += 1
            if success:
                break
        streams = (lhs[:i], rhs[:j])
        if streams not in seen:
            seen.add(streams)
            yield tuple(list(s) for s in streams), int(success), events


def machine():
    module = compile_source(SOURCE, loops='keep')
    groups = {name: list(histories(name == 'wait_both')) for name in ('wait_both', 'wait_either')}
    require(tuple(map(len, groups.values())) == (241, 17), 'incomplete history corpus')
    for name, cases in groups.items():
        for streams, result, events in cases:
            out = run(module, name, [dict(reads=s) for s in streams])
            require(
                out['result'] == result and list(map(tuple, out['events'])) == events,
                f'wrong interpreter events in {name}',
            )
        print(f'PASS {name}: {len(cases)} distinct observed histories', flush=True)
    symbols = traces = mutants = 0
    unique = set()
    for mode in POLICIES:
        raw = checked_ir(SOURCE, module, True, loops=mode)
        for level in (1, 2, 3):
            obj = emit(raw, 'aarch64', 'obj', level)
            for name, cases in groups.items():
                code = tuple(instructions(obj, name))
                compare(code, name, cases)
                symbols += 1
                traces += len(cases)
                if (name, code) in unique:
                    continue
                unique.add((name, code))
                negative(code, name, cases)
                mutants += 1
                # A wrong signal at the first access must not be hidden
                # behind the same returned value or the same read counts.
                saved = list(code)
                at = next(i for i, s in enumerate(code) if s.startswith('ldar '))
                saved[at] = saved[at].replace('[x0]', '[x1]')
                require(saved != list(code), 'unexpected first address')
                try:
                    compare(saved, name, cases)
                except ValueError:
                    mutants += 1
                else:
                    raise ValueError('missed a signal swap')
        print('PASS AArch64', mode, 'O1-O3', flush=True)
    print(
        f'PASS {symbols} symbols, {len(unique)} distinct, {traces} trace comparisons, {mutants} negative controls'
    )


def expressions():
    """All operand polarities, 2 operators, both associations and default priority."""
    corpus = Corpus()
    executions = 0
    for bits in product((False, True), repeat=3):
        terms = [f'acquire({s})' + ('==0' if neg else '!=0') for s, neg in zip('abc', bits, strict=True)]
        for op, other in product(('&&', '||'), repeat=2):
            prefix, mid, suffix = terms
            base = f'{prefix} {op} {mid} {other} {suffix}'
            left = f'({prefix} {op} {mid}) {other} {suffix}'
            right = f'{prefix} {op} ({mid} {other} {suffix})'
            for expr, left_first in ((base, op == '&&' or other == '||'), (left, True), (right, False)):
                for body in (
                    'return E;',
                    'if E {return true;}return false;',
                    'guard E else return false;return true;',
                    'return when{E->true;else->false;};',
                    'let f:bool=E;return f;',
                ):
                    src = (
                        'proc f(a:signal<u32>,b:signal<u32>,c:signal<u32>)->bool uses[acquire(a),acquire(b),acquire(c)]{'
                        + body.replace('E', expr)
                        + '}'
                    )
                    m = corpus.record(src)
                    for values in product((0, 1), repeat=3):
                        events = []

                        def operand(i):
                            events.append(['acquire', 'abc'[i]])
                            return bool(values[i]) != bits[i]

                        def combine(x, operator, y):
                            return (x and y()) if operator == '&&' else (x or y())

                        if left_first:
                            want = combine(
                                combine(operand(0), op, lambda: operand(1)), other, lambda: operand(2)
                            )
                        else:
                            want = combine(
                                operand(0), op, lambda: combine(operand(1), other, lambda: operand(2))
                            )
                        data = run(m, 'f', list(values))
                        require(
                            data['result'] is want and data['events'] == events,
                            f'wrong order at {values}: {src}',
                        )
                        executions += 1
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')
    print(f'PASS {executions} truth table rows and exact event sequences', flush=True)


if __name__ == '__main__':
    expressions()
    machine()
