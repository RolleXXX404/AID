#!/usr/bin/env python3
"""Check local before(), replay E72, compare code and run the external SC example."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from aidllvm import emit_bundle, version
from audit import closed
from check import compile_source, compile_with_proofs
from objectinfo import inspect_elf, require
from test_before import (
    ABA,
    BRANCH,
    EARLY,
    EXCLUSIVE,
    FRAME,
    LAZY,
    LIMITS,
    NESTED,
    ORDER_AB,
    ORDER_BA,
    ORDERED_FRAME,
    REVERSED,
    SNAPSHOT,
    bounded,
    order_cases,
    schedules,
)
from test_history import without_contracts
from verification.frontend import RUST, checked_ir
from verification.observations import witness
from verification.postconditions import rust
from verification.proof import z3_api
from verification.publication import instructions
from verification.retry_contracts import compare
from verification.system_contracts import replay


def cases(all_limits):
    yield 'snapshot', ORDER_AB, SNAPSHOT
    yield 'frame_gate', FRAME, ORDERED_FRAME
    for name, src in [
        ('aba', ABA),
        ('split', BRANCH),
        ('nested', NESTED),
        ('choose', LAZY),
        ('early', EARLY),
    ]:
        yield name, without_contracts(src), src
    for n in LIMITS if all_limits else (4,):
        yield f'bounded_{n}', bounded(n, ordered=False), bounded(n)


def diagnostics(with_rust):
    outputs = {}
    for tool, cmd in [('Python', [sys.executable, '-B', ROOT / 'aidc.py']), ('Rust', [RUST])][
        : 1 + int(with_rust)
    ]:
        results = {}
        for label, src, cause, order in [
            ('reversed', REVERSED, 'false', ['payload', 'epoch']),
            (
                'self',
                SNAPSHOT.replace('epoch, 0, payload, 0', 'epoch, 0, epoch, 0'),
                'false',
                ['epoch', 'payload'],
            ),
            ('early', EARLY.replace('reads(b)==0 || ', ''), 'undefined', ['a']),
            ('exclusive', EXCLUSIVE.replace('CLAIM', 'before(a,0,b,0)'), 'undefined', None),
        ]:
            model = witness(cmd, src, 'E72')
            require(model['cause'] == cause, f'{tool} {label}: wrong definedness')
            if order is not None:
                require(model['acquire_order'] == order, f'{tool} wrong event order')
            else:
                require(model['acquire_order'] in (['a'], ['b']), 'inactive arm in counterexample')
            results[label] = model
        outputs[tool] = results
        print(f'PASS {tool} before: reversed and self false, early and disjoint undefined', flush=True)
    return outputs


def objects(with_rust, all_limits):
    tests = tuple(cases(all_limits))
    solver = z3_api()
    observations = []
    for name, bare, annotated in tests:
        compiled, proofs = compile_with_proofs(annotated)
        require(len(proofs) == 1, 'wrong order proof count')
        (proof,) = proofs
        queries = [proof.query]
        if with_rust:
            queries.append(rust('prove', '-', '--format', 'smt2', source=annotated))
        for query in queries:
            require(
                query.startswith('(set-logic QF_BV)\n')
                and not any(item in query for item in ('(forall', '(exists', '(Array')),
                'wrong logic',
            )
            replay(solver, query, proof.conditions, False)
        for target in ('aarch64', 'riscv64', 'x86_64'):
            mod = compiled if target == 'aarch64' else compile_source(annotated, target)
            ir = checked_ir(annotated, mod, with_rust)
            baseline = checked_ir(bare, compile_source(bare, target), with_rust)
            require(baseline == ir and '@before' not in ir and 'alloca' not in ir, 'order changed raw IR')
            for level in range(4):
                first = emit_bundle(baseline, target, level)
                second = emit_bundle(ir, target, level)
                require(first == second, 'different target IR, assembly or ELF')
                closed(second['obj'])
                info, _ = inspect_elf(second['obj'], target, {})
                observations.append(
                    dict(
                        example=name,
                        target=target,
                        level=level,
                        ir_sha256=sha256(ir.encode()).hexdigest(),
                        elf_sha256=sha256(second['obj']).hexdigest(),
                        functions=[(row['name'], row['bytes'], row['sha256']) for row in info['functions']],
                    )
                )
        print(
            f'PASS before {name}: {proof.conditions} claims, {len(queries)} encodings, '
            '12 identical LLVM and ELF pairs',
            flush=True,
        )
    return observations


def machine_sanity():
    """Only for the two identified A64 leaves. This does not model ARM concurrency."""
    hashes = []
    for src, label, expected in [
        (
            SNAPSHOT,
            'epoch-payload',
            ['ldar w8, [x0]', 'ldar w9, [x1]', 'cmp w8, #0', 'csel w0, wzr, w9, eq', 'ret'],
        ),
        (
            ORDER_BA,
            'payload-epoch',
            ['ldar w8, [x1]', 'ldar w9, [x0]', 'cmp w9, #0', 'csel w0, wzr, w8, eq', 'ret'],
        ),
    ]:
        ir = compile_source(src).ir
        for opt in (1, 2, 3):
            data = emit_bundle(ir, 'aarch64', opt)['obj']
            code = instructions(data, 'snapshot')
            require(code == expected, f'unrecognised snapshot machine sequence: {code}')
            info, _ = inspect_elf(data, 'aarch64', {})
            hashes.append(
                dict(reader=label, optimization=opt, code=code, sha256=info['functions'][0]['sha256'])
            )
    print('PASS A64 snapshot: exact LDAR operands, compare and result at O1-O3 for both bodies')
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument(
        '--all-limits', action='store_true', help='include all five retry limits in the ELF comparison'
    )
    parser.add_argument('-o', '--output', type=Path)
    args = parser.parse_args()
    compare('before', order_cases(), args.rust)
    sc = {'OrderAB': list(schedules(ORDER_AB)), 'OrderBA': list(schedules(ORDER_BA))}
    for name, expected in [('OrderAB', 0), ('OrderBA', 1)]:
        require(len(sc[name]) == 6 and sum(e['stale'] for e in sc[name]) == expected, 'wrong SC oracle')
        print(f'PASS SC only {name}: {expected}/6 stale responses')
    report = dict(
        llvm=version(),
        sc=sc,
        diagnostics=diagnostics(args.rust),
        machine=machine_sanity(),
        pairs=objects(args.rust, args.all_limits),
    )
    if args.output:
        with args.output.open('x', encoding='utf-8') as file:
            json.dump(report, file, indent=2, ensure_ascii=False)
            file.write('\n')
    print(f'PASS before: {len(report["pairs"])} matching object pairs')


if __name__ == '__main__':
    main()
