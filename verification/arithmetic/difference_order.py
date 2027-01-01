"""Check the real SMT comparison emitted for two checked integer differences."""

from itertools import product
import re
import subprocess
from time import perf_counter_ns

from check import compile_with_proofs
from objectinfo import require
from verification.frontend import RUST

RELATIONS = {'<': 'lt', '>': 'gt', '<=': 'le', '>=': 'ge'}
TYPES = ('i32', 'i64', 'u32', 'u64')
PARTS = ('(= p0 p2)', '(and (distinct p0 p2) (= p1 p3))', '(and (distinct p0 p2) (distinct p1 p3))')
SHORTCUT = r'\(ite \(= \w+ \w+\) \(bv[us](?:le|lt|ge|gt) '


def declaration(ty):
    profile = 'fp,' if ty.startswith('f') else ''
    return (
        f'record Window{{hi:{ty};lo:{ty};}} '
        f'proc order(a:{ty},b:{ty},w:edit Window,upper:bool)->bool uses[{profile}read(w),write(w)]'
    )


def fixture(ty, op, left='-', right='-'):
    # The skipped arm gives us the actual lowering without assuming that
    # either subtraction is defined. The proof below discards the whole claim.
    return (
        declaration(ty) + f' ensures[true || (w.hi {left} w.lo {op} old(w.hi) {right} old(w.lo))]'
        '{if upper{w.hi=a;}else{w.lo=b;}return true;}'
    )


def update_cases():
    """Track the original join through reads, but never through a new store."""
    original = fixture('i64', '<')
    for keep, edits in (
        (True, ('', 'if upper{}else{}', 'if upper{if upper{}else{}}else{}', 'if upper{let k=w.hi;}')),
        (
            False,
            (
                'w.hi=a;',
                'w.hi=w.hi;',
                'w.lo=w.hi;',
                'let k=w.hi;w.hi=k;',
                'let k=w.hi;w.hi=a;w.hi=k;',
                'if upper{w.hi=w.hi;}',
                'if upper{if upper{w.hi=w.hi;}}else{}',
                'if upper{w.hi=a;}else{w.lo=b;}',
            ),
        ),
    ):
        for edit in edits:
            yield original.replace('return true;', edit + 'return true;'), keep


def scripts(source):
    _, (proof,) = compile_with_proofs(source)
    rust = subprocess.check_output(
        [RUST, 'prove', '-', '--proc', 'order', '--format', 'smt2'], input=source.encode(), timeout=30
    ).decode('ascii')
    return ('Python', proof.query), ('Rust', rust)


def extract(script, width, comparison):
    """Import only the two subtraction definitions and the comparison."""
    # Replace the actual memory definitions with four independent words,
    # including pairs the source procedure may not produce.
    operands = re.findall(
        rf'^\(define-fun [ev]\d+ \(\) \(_ BitVec {width}\) \(bvsub (\w+) (\w+)\)\)$', script, re.M
    )
    require(len(operands) == 2, 'expected two differences')
    mapping = {word: f'p{i}' for i, word in enumerate((*operands[0], *operands[1]))}
    require(len(mapping) == 4, 'the four endpoints must be independent')
    script = re.sub(r'\b\w+\b', lambda m: mapping.get(m[0], m[0]), script)
    definitions = []
    for a, b in (('p0', 'p1'), ('p2', 'p3')):
        pattern = rf'^\(define-fun [ev]\d+ \(\) \(_ BitVec {width}\) \(bvsub {a} {b}\)\)$'
        (line,) = re.findall(pattern, script, re.M)
        definitions.append(line)
    candidates = [line for line in script.splitlines() if '(ite (= p0 p2)' in line]
    (formula,) = candidates
    match = re.fullmatch(r'\(define-fun ([ev]\d+) \(\) Bool \(ite .+\)\)', formula)
    require(
        match and f'({comparison} p3 p1)' in formula and f'({comparison} p0 p2)' in formula,
        'missing common-endpoint comparison',
    )
    declarations = [f'(declare-const p{i} (_ BitVec {width}))' for i in range(4)]
    prelude = (
        '\n'.join(['(set-logic QF_BV)', '(set-option :timeout 5000)', *declarations, *definitions]) + '\n'
    )
    return prelude, formula, match[1]


def solve(src, expected, label):
    start = perf_counter_ns()
    run = subprocess.run(
        ['z3', '-in', '-smt2'], input=src.encode('ascii'), capture_output=True, check=True, timeout=15
    )
    require(
        not run.stderr and run.stdout.split() == [expected],
        f'{label}: {run.stdout[:120]!r} {run.stderr[:120]!r}',
    )
    return (perf_counter_ns() - start) / 1e6


def verify(script, ty, op):
    w = int(ty[1:])
    relation = 'bv' + ty[0].replace('i', 's') + RELATIONS[op]
    prefix, formula, name = extract(script, w, relation)
    reference = f'({relation} (bvsub p0 p1) (bvsub p2 p3))'
    challenge = f'(assert (distinct {reference} {name}))\n(check-sat)\n'
    times = []
    # Exhaustive disjoint split. No restriction on values or representability.
    for region in PARTS:
        query = prefix + formula + '\n' + f'(assert {region})\n' + challenge
        times.append(solve(query, b'unsat', f'{ty} {op} {region}'))
    # Three bad versions must disagree on concrete inputs. Include a wrapping
    # result, for which even an otherwise valid cancellation is wrong.
    lo = (1 << (w - 1)) if ty.startswith('i') else 0
    controls = (
        (formula.replace(f'({relation} p3 p1)', f'({relation} p1 p3)'), (2, 1, 2, 0)),
        (formula.replace(f'({relation} p0 p2)', f'({relation} p2 p0)'), (1, 0, 2, 0)),
        (f'(define-fun {name} () Bool (ite (= p0 p2) ({relation} p3 p1) {reference}))', (lo, 1, lo, 0)),
    )
    for mutant, words in controls:
        require(mutant != formula, 'ineffective negative control')
        pins = ''.join(f'(assert (= p{i} (_ bv{k} {w})))\n' for i, k in enumerate(words))
        solve(prefix + mutant + '\n' + pins + challenge, b'sat', f'bad {ty} {op} {words}')
    return times


def main():
    count = 0
    for source, expected in update_cases():
        for label, script in scripts(source):
            require(bool(re.search(SHORTCUT, script)) == expected, f'{label} version mismatch: {source}')
        count += 1
    print(f'PASS {count} paired record version checks', flush=True)
    timings = []
    for ty, op in product(TYPES, RELATIONS):
        for label, script in scripts(fixture(ty, op)):
            samples = verify(script, ty, op)
            timings.extend(samples)
            print(
                f'PASS {label} {ty} {op}, {len(script)} bytes, 3 UNSAT and 3 controls SAT, '
                f'ms {[round(v, 3) for v in samples]}',
                flush=True,
            )
    print(f'PASS {len(timings)} UNSAT, {len(timings)} SAT controls, 5000 ms per query')


if __name__ == '__main__':
    main()
