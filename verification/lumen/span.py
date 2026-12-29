"""Reproduce the two span encodings, compare against a longest-prefix model, and time Z3."""

import argparse
import json
from pathlib import Path
import re

from check import compile_source
from model import run
from objectinfo import require
import solver_bridge
from syntax import AidError
from verification.frontend import checked_ir
from verification.lumen import case, digest, output, report, stats
from verification.postconditions import rust
from verification.proof import mismatch
from verification.proof_cases import TARGET, prove, split_query, timed_replay
from verification.research.context_profile import costs, expressions, previous_first
from verification.research.goal_profile import api

OLD = b'(check-sat-using (then ctx-simplify solve-eqs qfbv))'
# Digests of the exported requests sent to Z3 before the fix (57bda3d).
ORIGINAL = {
    'python': 'c2467acf1b879171f90dfaca0568892e7a5150689b74e313039f7d90de2dffc7',
    'rust': '62568b73f4840692ac9a7aae722bda653898a16d1cd6a8a38a8d9b6dbe0ed62d',
}
MAXIMAL = [
    'result >> 8 == 1 && (result & 255) < 20 => (dirty & flat & (same | 1) & (1 << (result & 31))) == 0',
    'result == 513 => (dirty & 3) != 3 || (flat & 3) != 0',
    'result == 514 => (dirty & 7) != 7 || (flat & 7) != 0',
]


def sources(read):
    phi = read('experiments/span-phi.aid')
    packet = read('aid/packet.aid')
    guard = packet[packet.index('// One bit') :]
    require(phi.split('    let keep')[0] == guard.split('    let keep')[0], 'mismatched contracts')
    return {'phi': phi, 'guard': guard}


def stronger(source):
    require(source.count('    ] {') == 1, 'unexpected contract boundary')
    return source.replace('    ] {', ',\n' + ',\n'.join(MAXIMAL) + '\n    ] {')


def longest(mask, limit, opcode):
    # Direct table of all low-bit prefixes, with the largest match outermost.
    value = '#x00000000'
    for i in range(1, limit + 1):
        need = f'#x{(1 << i) - 1:08x}'
        value = f'(ite (= (bvand {mask} {need}) {need}) #x{opcode * 256 + i:08x} {value})'
    return value


def difference(lib, query):
    header, _ = split_query(query)
    require(header.count(b'(declare-const ') == 3 and b'(assert ' not in header, 'unexpected assumptions')
    fill = longest('(bvand (bvand p0 p1) (bvor p2 #x00000001))', 20, 1)
    blit = longest('(bvand p0 (bvnot p1))', 3, 2)
    spec = header.decode('ascii') + f'(define-fun expected () (_ BitVec 32) (bvor {fill} {blit}))\n'
    # At most one prefix can be nonempty. Every outcome must be covered once.
    return mismatch(
        lib, '(ite (= coverage #x00000001) ret #xffffffff)', spec=spec, inputs=('p0', 'p1', 'p2'), bits=32
    )


def one_edit(text, old, new):
    require(text.count(old) == 1, 'ambiguous mutation')
    return text.replace(old, new)


def rejection(text, claim, cause):
    try:
        compile_source(text, TARGET)
    except AidError as ex:
        require(ex.code == 'E72', 'unexpected rejection')
        python = ex.counterexample
    else:
        raise ValueError('missed rejection')
    data = json.loads(
        rust('check', '-', '--target', TARGET, '--diagnostic-format=json', expected=1, source=text)
    )
    require(data['code'] == 'E72', 'Rust rejection missing')
    bare = re.sub(r'ensures\s*\[.*?\](?=\s*\{)', '', text, flags=re.S)
    model = compile_source(bare, TARGET)
    for witness in [python, data['counterexample']]:
        require(witness['cause'] == cause and witness['condition'] == claim, 'wrong diagnostic')
        args = [int(witness['inputs'][name]) for name in ('dirty', 'flat', 'same')]
        actual = run(model, 'span', args)['result']
        require(actual == int(witness['result']), 'witness did not replay')
    return dict(python=python, rust=data['counterexample'])


def controls(lib, phi):
    rows = []
    for old, new, claim, cause in [
        ('length = i + 1;', 'length = 20;', 8, 'false'),
        ('same | 1);', 'same | 3);', 10, 'false'),
        ('result & 255) >= 1', '(result & 255)-21) >= 1', 3, 'undefined'),
    ]:
        rows.append(rejection(one_edit(phi, old, new), claim, cause))
    print('PASS 3 controls with both solvers, false and undefined, E72 replayed')
    for i, (old, new) in enumerate(
        [
            ('length = i + 1;', 'length = i;'),
            ('return 514;', 'return 513;'),
            ('return 515;', 'return 514;'),
        ],
        11,
    ):
        text = one_edit(phi, old, new)
        witnesses = {k: difference(lib, v) for k, v in prove(lib, text)['span'].items()}
        require(all(witnesses.values()), 'no observable difference')
        rows.append(dict(shorter=witnesses, rejected=rejection(stronger(text), i, 'false')))
    print('PASS 3 shorter runs meet the original clauses, SAT vs longest prefix, E72 with maximality')
    return rows


def verify(lib, read, args):
    results = []
    queries = {}
    bodies = sources(read)
    for key, text in bodies.items():
        queries[key] = prove(lib, text)['span']
        extended = stronger(text)
        larger = prove(lib, extended)['span']
        a = checked_ir(text, compile_source(text, TARGET), True)
        b = checked_ir(extended, compile_source(extended, TARGET), True)
        require(a == b, 'stronger contract changed code')
        for frontend, query in queries[key].items():
            header, checks = split_query(query)
            require(len(checks) == 10 and len(split_query(larger[frontend])[1]) == 13, 'unexpected claims')
            require(difference(lib, query) is None, 'unexpected prefix result')
            rec = dict(
                case=key,
                frontend=frontend,
                bytes=len(query),
                sha256=digest(query),
                longest_prefix='unsat',
                requests=len(checks),
                costs=costs(header),
                terms=[expressions(lib, header, i) for i in range(len(checks))],
            )
            if args.export:
                (args.export / f'{key}-{frontend}.smt2').write_bytes(query)
            if key == 'phi':
                old = query.replace(solver_bridge.BOUNDED_CONTEXT.encode(), OLD)
                require(
                    old.count(OLD) == 10 and digest(old) == ORIGINAL[frontend], 'changed proof obligations'
                )
                rec['previous'] = dict(bytes=len(old), sha256=digest(old))
                if args.previous:
                    rec['previous'].update(previous_first(lib, old))
                    print('Historical control', frontend, 'claim 1', rec['previous']['status'], flush=True)
            print('PASS', key, frontend, len(query), 'bytes, exact longest prefix UNSAT, 10 and 13 claims')
            results.append(rec)
    negative = controls(lib, bodies['phi'])
    # Rotate query order across rounds. Exclude parsing, includes push/assert/check/pop.
    groups = [split_query(data) for pair in queries.values() for data in pair.values()]
    samples = [[] for _ in groups]
    for r in range(-2, args.rounds):
        for offset in range(len(groups)):
            i = (offset + r) % len(groups)
            ns = timed_replay(lib, *groups[i])
            if r >= 0:
                samples[i].append(ns)
    for rec, rows in zip(results, samples, strict=True):
        total = stats([sum(row) for row in rows])
        rec.update(
            total_ns=total, per_claim_ns=[stats(col) for col in zip(*rows, strict=True)], raw_ns=rows
        )
        print(
            rec['case'],
            rec['frontend'],
            f'sum of checks ms, median {total["median"] / 1e6:.3f}, p95 {total["p95"] / 1e6:.3f}',
        )
    report(
        args.json,
        z3=solver_bridge.version(),
        target=TARGET,
        warmup=2,
        rounds=args.rounds,
        measurements=results,
        controls=negative,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--export', type=Path, help='new directory for local SMT-LIB exports')
    parser.add_argument(
        '--previous', action='store_true', help='time the old strategy on claim 1 separately'
    )
    parser.add_argument('--rounds', type=int, default=24)
    args = parser.parse_args()
    require(args.rounds > 0, 'positive rounds required')
    read = case(args.lumen)
    for path in (args.export, args.json):
        output(path, args.lumen)
    if args.export:
        args.export.mkdir()
    verify(api(), read, args)
    print('exit 0')


if __name__ == '__main__':
    main()
