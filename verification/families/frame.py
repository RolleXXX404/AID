"""First-valid choices, skipped grants and growth of independent retry budgets."""

from collections import Counter
from itertools import product
import json
from pathlib import Path

from aidllvm import emit_bundle
from check import compile_source
from mutation_model import trace, arguments
from mutation_sites import Body
from objectinfo import require
from semantic_verify import checked

LAB = Path(__file__).resolve().parents[1] / 'lab'
NAME = 'queue_frame'
OLD = (LAB / 'FrameGateOrdered.aid').read_text('ascii')
NEW = (LAB / 'FrameGateAll.aid').read_text('ascii')
ARGS = json.loads((LAB / 'framegate.json').read_text())['args']
LIMITS = {'ready': ('b', 'Buffer', 'BUFFER_TRIES', 4), 'route': ('p', 'Plane', 'PLANE_TRIES', 3)}


def approved(text):
    mod, err, _ = checked(text, 'aarch64', True)
    require(not err, str(err))
    return mod


def run_case(mod, x, y):
    return trace(mod, NAME, [*ARGS[:3], {'reads': list(x)}, {'reads': list(y)}, *ARGS[5:]])


def selected(out):
    require(out['result'] == 0, 'expected a publication')
    row = out['slots']['cmd']['row']
    return row['surface'], row['target']


def first_valid(mod):
    counts = Counter()
    for x in product((0, 1, 2, 99), repeat=4):
        for y in product((0, 1, 99), repeat=3):
            a = next((i for i, n in enumerate(x) if n < 3), None)
            b = next((i for i, n in enumerate(y) if n < 2), None)
            nr = 4 if a is None else a + 1
            np = 0 if a is None else 3 if b is None else b + 1
            code = 1 if a is None else 2 if b is None else 0
            answer = run_case(mod, x, y)
            require(
                answer['result'] == code and answer['acquire_order'] == ['ready'] * nr + ['route'] * np,
                'wrong poll trace',
            )
            if code == 0:
                require(selected(answer) == (ARGS[5][x[a]], ARGS[6][y[b]]), 'wrong first valid words')
            else:
                require(
                    answer['slots']['cmd'] == ARGS[1]
                    and answer['slots']['log'] == ARGS[2]
                    and answer['receipts']['req'] == ARGS[0],
                    'cursor or data changed on refusal',
                )
            counts[code] += 1
    require(counts == {0: 6630, 1: 27, 2: 255}, 'unexpected coverage')
    print(f'PASS 6912 independent first-valid traces, outcomes={dict(sorted(counts.items()))}', flush=True)


def skip_front(text, ready, route):
    for (signal, (key, _, cap, n)), k in zip(LIMITS.items(), (ready, route), strict=True):
        if k:
            ignored = ''.join(f'let prior_{key}{i}=acquire({signal});' for i in range(k))
            text = text.replace(f'let mut {key}:', ignored + f'let mut {key}:').replace(
                f'limit {cap}', f'limit {n - k}'
            )
    return text


def extend(text, signal, mode):
    key, kind, cap, n = LIMITS[signal]
    text = text.replace(f'{cap}: u32 = {n};', f'{cap}: u32 = {n + 1};')
    if mode == 'normal':
        return text
    read = f'{key} = acquire({signal});'
    extra = f'let lost = acquire({signal});'
    if mode == 'counter':
        return (
            text.replace(f'let mut {key}:', f'let mut attempt:u32=0;let mut {key}:')
            .replace(read, f'attempt+=1; if attempt=={n} {{ {extra} }} {read}')
            .replace(f'limit {cap}', f'limit {n}')
        )
    test = f'{key} !is {kind}'
    start = text.index('do {', text.index(f'let mut {key}:'))
    end = text.index('exhausted {', start) + len('exhausted ')
    body = extra + read
    for _ in range(n - 1):
        body = read + f' if {test} {{ {body} }}'
    return text[:start] + body + f' if {test} ' + text[end:]


def rejected(test, base, index=None):
    _, err, frontends = checked(test, 'aarch64', True)
    require(err and err.code == 'E72', str(err))
    body = Body(test, base, NAME)
    plain = compile_source(body.interpreted_source(test))
    primary = err.counterexample
    for data in frontends.values():
        model = data['counterexample']
        family = model['family']
        require(
            family == primary['family']
            and model['cause'] == 'false'
            and model['condition'] == primary['condition'],
            'inconsistent family diagnosis',
        )
        i = family['index']
        require(family['binder'] == 'i' and (index is None or i == index), 'wrong family index')
        args = arguments(plain.exports[NAME], model['inputs'], model['observations'])
        answer = trace(plain, NAME, args)
        observed = answer['observations']
        require(
            answer['acquire_order'] == model['acquire_order'] and str(answer['result']) == model['result'],
            'bad replay',
        )
        require(
            observed == {k: list(map(int, v)) for k, v in model['observations'].items()}, 'wrong values'
        )
        require(
            any(
                len(observed[k]) > i and observed[k][i - 1] < limit
                for k, limit in [('ready', 3), ('route', 2)]
            ),
            'no skipped grant',
        )
    return plain


def main():
    original, compact = map(approved, (OLD, NEW))
    require(
        len(compact.procs[NAME].ensures) == 20 and len(compact.procs[NAME].families) == 5,
        'missing source families',
    )
    require(original.ir == compact.ir, 'changed raw IR')
    for target in ('aarch64', 'riscv64', 'x86_64'):
        cfg = [compile_source(s, target) for s in (OLD, NEW)]
        for opt in range(4):
            require(
                emit_bundle(cfg[0].ir, target, opt) == emit_bundle(cfg[1].ir, target, opt), 'changed binary'
            )
    print('PASS 20 claims, 5 family elements, 12 identical build pairs O0-O3', flush=True)
    first_valid(compact)
    for a, b in product(range(4), range(3)):
        if a or b:
            rejected(skip_front(NEW, a, b), compact)
    print(
        'PASS all 11 skipped-prefix controls, 22 concrete replays, same E72 family and position', flush=True
    )
    for signal, x, y, bad in [
        ('ready', [99, 99, 99, 2, 0], [1], (101, 902)),
        ('route', [2], [99, 99, 1, 0], (303, 901)),
    ]:
        n = LIMITS[signal][-1]
        normal = approved(extend(NEW, signal, 'normal'))
        require(normal.ir == approved(extend(OLD, signal, 'normal')).ir, 'changed correct implementation')
        require(selected(run_case(normal, x, y)) == (303, 902), 'wrong larger budget choice')
        for mode in ('unroll', 'counter'):
            mutant = rejected(extend(NEW, signal, mode), normal, n)
            missed = approved(extend(OLD, signal, mode))
            require(
                missed.ir == mutant.ir and selected(run_case(missed, x, y)) == bad,
                'explicit clauses did not reproduce the uncovered position',
            )
            require(selected(run_case(mutant, x, y)) == bad, 'control not observable')
            print(
                f'PASS {signal} {mode} {n} -> {n + 1} full other budget, old list accepted, family E72 i={n}, (303,902) -> {bad}',
                flush=True,
            )


if __name__ == '__main__':
    main()
