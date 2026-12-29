"""Independent arithmetic and raw-IR checks for finite grouped iteration."""

import argparse
from math import ceil
import re
from statistics import median

from check import compile_source
from loopir import POLICIES
from objectinfo import require
from verification.frontend import checked_ir
from verification.vector.equivalence import Query, bv, run, z3_api

MAX = (1 << 64) - 1
FACTORS = (1, 2, 4, 8, 16)


def coordinates():
    """Order-preserving correspondence [lo, hi) <-> [0, max(hi, lo)-lo)."""
    q = Query()
    for name in ('lo', 'hi', 'x', 'y'):
        q.input(name, 64)
    top = q.term('(ite (bvult hi lo) lo hi)', 64)
    span = q.term(f'(bvsub {top} lo)', 64)
    real = q.term('(bvadd lo x)', 64)
    q.failures.append(f'(bvult {top} lo)')
    q.failures.append(f'(and (bvule hi lo) (distinct {span} {bv(0, 64)}))')
    q.equal(f'(bvult x {span})', f'(and (bvuge {real} lo) (bvult {real} hi))')
    q.failures.append(f'(and (bvult x y) (bvule y {span}) (bvuge {real} (bvadd lo y)))')
    q.equal(f'(bvsub {real} lo)', 'x')
    q.equal('(bvadd lo (bvsub x lo))', 'x')
    q.equal(f'(bvadd lo {span})', top)
    # Keep order and invertibility as separate obligations. Combining all
    # carry chains in one SAT instance can exceed the five-second budget.
    return ['\n'.join([*q.lines, f'(assert {term})', '(check-sat)', '']) for term in q.failures]


def partition(k, broken=False):
    """Align the length, not the original index. A wrong boundary must be SAT."""
    q = Query()
    q.input('lo', 64)
    q.input('top', 64)
    distance = q.term('(bvsub top lo)', 64)
    prefix = q.term(f'(bvand {distance} {bv(-k, 64)})', 64)
    rest = q.term(f'(bvand {distance} {bv(k - 1, 64)})', 64)
    middle = q.term(f'(bvsub top {rest})', 64)
    if broken:
        middle = q.term(f'(bvadd {middle} {bv(1, 64)})', 64)
    q.equal(middle, f'(bvadd lo {prefix})')
    q.equal(f'(bvadd {prefix} {rest})', distance)
    q.failures.append(f'(bvugt {prefix} {distance})')
    q.failures.append(f'(bvuge {rest} {bv(k, 64)})')
    q.failures.append(f'(and (= lo {bv(0, 64)}) (distinct {middle} (bvand top {bv(-k, 64)})))')
    return q.query()


def coverage(k):
    """Prove the step and unique group in relative (full u64) coordinates."""
    q = Query()
    for name in ('length', 'iv', 'x', 'lane'):
        q.input(name, 64)
    zero, one, step, mask, align = [bv(n, 64) for n in (0, 1, k, k - 1, -k)]
    end = q.term(f'(bvand length {align})', 64)
    live = f'(and (bvult iv {end}) (= (bvand iv {mask}) {zero}))'
    following = q.term(f'(bvadd iv {step})', 64)
    q.failures.append(f'(and {live} (or (bvule {following} iv) (bvugt {following} {end})))')
    # A symbolic lane covers all positions without K separate carry chains.
    index = q.term('(bvadd iv lane)', 64)
    q.failures.append(f'(and {live} (bvult lane {step}) (or (bvult {index} iv) (bvuge {index} length)))')
    base = q.term(f'(bvand x {align})', 64)
    q.failures.append(
        f'(and (bvult x {end}) (or (bvuge {base} {end}) (bvugt {base} x) '
        f'(bvuge x (bvadd {base} {step})) (distinct (bvand {base} {mask}) {zero})))'
    )
    q.failures.append(f'(and {live} (bvuge x iv) (bvult x {following}) (distinct iv {base}))')
    q.failures.append(f'(and (bvuge x {end}) (bvult x length) (bvule (bvadd x {one}) x))')
    return q.query()


def arithmetic():
    solver = z3_api()
    first = coordinates()
    times = [run(solver, formula) for formula in first]
    volume = sum(map(len, first))
    for k in FACTORS:
        for generate in (partition, coverage):
            formula = generate(k)
            elapsed = run(solver, formula)
            volume += len(formula)
            times.append(elapsed)
        run(solver, partition(k, True), 'sat')
    print(
        f'PASS groups {FACTORS}: {len(times)} UNSAT, {len(FACTORS)} mutated boundaries SAT, '
        f'{volume} bytes, median {median(times) / 1e6:.3f} ms, '
        f'p95 {sorted(times)[ceil(0.95 * len(times)) - 1] / 1e6:.3f} ms',
        flush=True,
    )


def template(start, stop, dynamic):
    head = f'for i in {start}..' + (f'n limit {stop}' if dynamic else str(stop))
    fail = 'else return 991;' if dynamic else ''
    return (
        f'proc walk(n:u64,seed:u64)->u64 uses[]{{let mut x=seed; {head}{{x=(x ^ i) +% 1;}}{fail}return x;}}'
    )


def read(ir):
    """Decode a strict subset. Every xor records the exact current induction value."""
    blocks = {}
    label = None
    for line in ir.split('{\n', 1)[1].split('\n}', 1)[0].splitlines():
        if line.endswith(':'):
            label = line[:-1]
            require(label not in blocks, 'duplicate block')
            blocks[label] = ([], [])
            continue
        phis, steps = blocks[label]
        op = line.strip().split(', !llvm.loop !')[0]
        if op.startswith('br label %'):
            steps.append(('jump', op[10:]))
        elif m := re.fullmatch(r'br i1 (%\S+), label %(\w+), label %(\w+)', op):
            steps.append(('branch', *m.groups()))
        elif op.startswith('ret i64 '):
            steps.append(('return', op[8:]))
        else:
            name, rhs = op.split(' = ')
            if rhs.startswith('phi i64 '):
                pairs = re.findall(r'\[ ([^,]+), %(\w+) \]', rhs)
                require(len(pairs) >= 2 and not steps, 'malformed phi')
                phis.append((name, {src: value for value, src in pairs}))
            elif m := re.fullmatch(r'(add|sub|and|xor|icmp ult|icmp ule|icmp ugt) i64 ([^,]+), (\S+)', rhs):
                steps.append((m[1], name, m[2], m[3]))
            elif m := re.fullmatch(r'select i1 ([^,]+), i64 ([^,]+), i64 (\S+)', rhs):
                steps.append(('select', name, *m.groups()))
            else:
                raise ValueError(f'unsupported schedule instruction {rhs}')
    return blocks


def execute(blocks, count, seed):
    env = {'%p0': count, '%p1': seed}
    previous, current = None, 'entry'
    visited = []

    def operand(x):
        return env[x] if x.startswith('%') else int(x) & MAX

    for _ in range(4096):
        phis, steps = blocks[current]
        env.update({key: operand(args[previous]) for key, args in phis})
        for row in steps:
            op = row[0]
            if op == 'return':
                return operand(row[1]), visited
            if op in ('jump', 'branch'):
                dest = row[1] if op == 'jump' else row[2] if operand(row[1]) else row[3]
                previous, current = current, dest
                break
            if op == 'select':
                env[row[1]] = operand(row[3] if operand(row[2]) else row[4])
                continue
            _, key, x, y = row
            a, b = operand(x), operand(y)
            if op == 'add':
                env[key] = (a + b) & MAX
            elif op == 'xor':
                visited.append(b)
                env[key] = a ^ b
            elif op == 'sub':
                require(a >= b, 'underflow while computing a group boundary')
                env[key] = a - b
            elif op == 'and':
                env[key] = a & b
            elif op == 'icmp ult':
                env[key] = a < b
            elif op == 'icmp ule':
                env[key] = a <= b
            elif op == 'icmp ugt':
                env[key] = a > b
            else:
                raise ValueError(op)
        else:
            raise ValueError('missing terminator')
    raise ValueError('unexpected cycle')


def validate(blocks, start, stop, dynamic):
    counts = set(range(start, stop + 1)) if dynamic else {start}
    if dynamic:
        counts.update(x for x in (0, start - 1, stop + 1, 1 << 32, MAX) if 0 <= x <= MAX)
    for count in sorted(counts):
        expected = list(range(start, count if dynamic else stop)) if not dynamic or count <= stop else []
        seed = (count + 17) & MAX
        result = seed if not dynamic or count <= stop else 991
        for i in expected:
            result = ((result ^ i) + 1) & MAX
        actual, seen = execute(blocks, count, seed)
        require(
            seen == expected and actual == result, f'wrong visit order or result {start} {stop} {count}'
        )
    return len(counts)


def sweep(rust):
    cases = programs = controls = 0
    for start in (0, 3, (1 << 32) + 5, MAX - 256):
        stop = start + 256
        for dynamic in (False, True):
            source = template(start, stop, dynamic)
            module = compile_source(source, loops='keep')
            for mode in POLICIES:
                ir = checked_ir(source, module, rust, loops=mode)
                cases += validate(read(ir), start, stop, dynamic)
                programs += 1
                if mode == '4':
                    mutant = ir.replace('.i, 4\n', '.i, 5\n', 1)
                    require(mutant != ir, 'missing grouped increment')
                    try:
                        validate(read(mutant), start, stop, dynamic)
                    except ValueError:
                        controls += 1
                    else:
                        raise ValueError('skipped index undetected')
    print(
        f'PASS {programs} loop IR variants, {cases} executions of static and dynamic u64 ranges, '
        f'{controls} bad increments rejected'
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    arithmetic()
    sweep(args.rust)
    print('exit 0')


if __name__ == '__main__':
    main()
