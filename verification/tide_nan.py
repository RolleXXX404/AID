"""Check a compact FP contract against the pinned Tide case without modifying it."""

import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from bundle import generate
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from verification.frontend import RUST
from verification.solver_queries import driver, transcripts
from verification.tide import contents
from verification.tide_controls import verify


def abbreviate(text):
    # This is deliberately tied to a pinned set of contract expressions.
    # Both occurrences of each operand must agree character for character.
    pattern = re.compile(
        r'(?P<x>[\w.]+\[[^\]\n]+\])\s*==\s*(?P<y>[^|\n]+?)\s*\|\|\s*'
        r'\(is_nan\((?P=x)\)\s*&&\s*is_nan\((?P=y)\)\)'
    )
    short, count = pattern.subn(lambda m: f'equal_or_both_nan({m["x"]}, {m["y"]})', text)
    require(count == short.count('equal_or_both_nan(') == 29, 'unexpected equivalence idioms')
    print('Tide FP equalities', count, 'bytes', len(text.encode()), 'to', len(short.encode()), flush=True)
    return short


def expand_clause(clause):
    head, marker, operands = clause.partition('equal_or_both_nan(')
    if not marker:
        return clause, 0
    require(marker not in operands, 'unexpected nested predicate')
    depth = 1
    for pos, c in enumerate(operands):
        depth += (c == '(') - (c == ')')
        if depth == 0:
            x, y = operands[:pos].split(', ')
            return f'{head}(({x} == {y}) || (is_nan({x}) && is_nan({y}))){operands[pos + 1 :]}', 1
    raise ValueError('incomplete predicate')


def compare_schema(before, after, original, compact):
    """Check all JSON fields, including the text and locations that legitimately change."""
    old, new = json.loads(before), json.loads(after)
    lines, short_lines = original.splitlines(), compact.splitlines()
    replacements = locations = 0
    for kind in ('functions', 'procedures'):
        for left, right in zip(old[kind], new[kind], strict=True):
            for idx, clause in enumerate(right.get('ensures', [])):
                restored, count = expand_clause(clause)
                replacements += count
                right['ensures'][idx] = restored
            for key in ('calls', 'loops'):
                for a, b in zip(left.get(key, []), right.get(key, []), strict=True):
                    if a['line'] != b['line']:
                        require(
                            lines[a['line'] - 1] == short_lines[b['line'] - 1], 'different call or loop'
                        )
                        b['line'] = a['line']
                        locations += 1
    require((replacements, locations) == (23, 36), 'unexpected metadata changes')
    require(old == new, 'ABI or contract mismatch')
    return replacements, locations


def artifacts(files, original, compact, precision):
    profiles = {'x86_64': 'avx2', 'wasm32': 'simd128', 'aarch64': 'neon', 'riscv64': None}
    for target, profile in profiles.items():
        reference = None
        for text in (original, compact):
            module, proofs = compile_with_proofs(text, target)
            require(sum(p.conditions for p in proofs) == 108, 'missing Python claims')
            exports = ('survey', 'disturb', 'begin_solve', 'step', 'march') if target == 'wasm32' else ()
            bundle, report = generate(
                module,
                text.encode(),
                3,
                target != 'wasm32',
                simd=profile,
                no_builtins=True,
                wasm_export=exports,
                require_sumsq=['energy'],
            )
            require(report['sumsq']['energy']['elements'] == 16384, 'wrong reduction')
            parts = {p: bundle[p] for p in ('raw.ll', 'target.ll', 'module.s', 'abi.json', 'module.o')}
            if reference is None:
                reference = parts
                for name, part in parts.items():
                    path = Path('build') / precision / target / name
                    require(files[path] == part, f'{path} changed from the external reference')
            else:
                for name, part in parts.items():
                    if name == 'abi.json':
                        compare_schema(reference[name], part, original, compact)
                    else:
                        require(reference[name] == part, f'{precision}/{target}: {name} changed')
                rust = subprocess.check_output(
                    [RUST, 'raw', '-', '--target', target, '--require-sumsq', 'energy'],
                    input=text.encode(),
                    timeout=210,
                )
                require(module.ir.encode() == rust, 'different Rust IR')
        print(
            'PASS',
            precision,
            target,
            'O3 raw IR, target IR, assembly, object, same ABI after checking 23 laws and 36 locations',
            sha256(reference['module.o']).hexdigest(),
            flush=True,
        )


def plans(binary, source):
    _, proofs = compile_with_proofs(source)
    rust = transcripts(binary, source)
    require(
        len(proofs) == len(rust) == 13 and [p.procedure for p in proofs] == list(rust), 'procedure mismatch'
    )
    require(sum(p.conditions for p in proofs) == 108, 'contract count')
    result = {'Python': [], 'Rust': []}
    for p in proofs:
        count = p.query.count('(check-sat')
        require(count > 0, 'missing queries')
        replies = [b'unsat'] * count
        if p.entry_requirements:
            replies[0] = b'sat'
        for front, data in [('Python', p.query.encode()), ('Rust', rust[p.procedure])]:
            require(data.count(b'(check-sat') == count, f'{front} changed proof plan')
            result[front].append((p.procedure, data, replies))
    return result


def compare(binary, original, compact, precision, samples):
    forms = {}
    for version, source in [('long', original), ('short', compact)]:
        for front, plan in plans(binary, source).items():
            forms[front + ' ' + version] = plan
    times = {key: [] for key in forms}
    for i in range(samples):
        for label in forms if i % 2 == 0 else reversed(forms):
            start = perf_counter_ns()
            for name, data, expected in forms[label]:
                result = subprocess.run(
                    ['z3', '-smt2', '-in'], input=data, capture_output=True, timeout=160
                )
                require(
                    result.returncode == 0 and not result.stderr and result.stdout.split() == expected,
                    f'{label} {name} sample {i + 1}: unexpected reply {result.stdout[:200]!r}',
                )
            ms = (perf_counter_ns() - start) / 1e6
            times[label].append(ms)
            print(precision, label, i + 1, f'{ms:.3f} ms', flush=True)
    counts = set()
    for label, plan in forms.items():
        raw = b''.join(data for _, data, _ in plan)
        count = sum(len(expected) for _, _, expected in plan)
        counts.add(count)
        series = times[label]
        print(
            'PASS',
            precision,
            label,
            '108 claims',
            count,
            'queries',
            len(raw),
            'bytes',
            f'median {median(series):.3f} ms p95 {sorted(series)[ceil(0.95 * samples) - 1]:.3f} ms',
            'concatenated SMT',
            sha256(raw).hexdigest(),
            flush=True,
        )
    require(len(counts) == 1, 'changed query count')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--samples', type=int, default=1)
    parser.add_argument('--mode', choices=('all', 'artifacts', 'proof', 'controls'), default='all')
    parser.add_argument('--precision', nargs='+', choices=('f32', 'f64'), default=['f32', 'f64'])
    args = parser.parse_args()
    require(1 <= args.samples <= 100, 'expected 1..100 samples')
    pinned = {
        k: v
        for k, v in contents(args.source.resolve())
        if k.parts[0] in ('src', 'build') or k == Path('reports/controls.json')
    }
    law = pinned[Path('src/tide.aid')].decode()
    short = abbreviate(law)
    controls = json.loads(pinned[Path('reports/controls.json')])
    with TemporaryDirectory() as work, Session():
        if args.mode in ('all', 'proof'):
            binary = driver(Path(work))
        for precision in args.precision:
            pre = pinned[Path('src') / (precision + '.aid')].decode() + '\n'
            original = pre + law
            compact = pre + short
            if args.mode in ('all', 'proof'):
                with group_claims(8):
                    compare(binary, original, compact, precision, args.samples)
            if args.mode in ('all', 'artifacts'):
                artifacts(pinned, original, compact, precision)
            if args.mode in ('all', 'controls'):
                for size in (1, 8):
                    verify(compact, controls, precision, size)


if __name__ == '__main__':
    main()
