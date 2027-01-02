#!/usr/bin/env python3
"""Replay system contracts from both compilers and compare negative controls."""

import argparse
from pathlib import Path
import subprocess
import sys
import json

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]
from check import compile_with_proofs
from syntax import AidError
from verification.frontend import OUT, RUST
from verification.rust_frontend import Corpus
from verification.proof import z3_api, require
from test_functions import call_cases
from test_families import family_cases
from test_computed_guards import computed_cases
from test_named import named_cases
from test_iterations import loop_cases
from test_shifted import shifted_cases
from test_values import value_cases
from test_when import when_cases
from test_namespaces import module_cases, check_files
from test_ownership import owner_cases, borrow_matrix
from test_retry import retry_cases
from test_limits import depth_cases
from test_products import product_cases
from test_division import cases as division_cases, EXAMPLE as DIVISION
from test_signed import cases as signed_cases, EXAMPLE as SIGNED
from test_ordered_math import cases as order_cases, SCALE
from test_floating import cases as fp_cases, EXAMPLE as FLOATING
from test_conversions import cases as conversion_cases, EXAMPLE as CONVERSIONS
from test_fp_exits import cases as fp_exit_cases, EXAMPLE as INVERSE
from test_unwritten import cases as unwritten_cases
from test_precision import cases as precision_cases
from test_angles import cases as angle_cases
from test_front import cases as front_cases
from test_blocks import cases as block_cases
from test_internal_procs import cases as internal_cases
from test_edit_blocks import cases as edit_block_cases
from test_slices import cases as slice_cases
from test_buffers import cases as buffer_cases
from test_fp_preprocess import cases as fp_cast_cases
from test_fp_pointwise import cases as fp_pointwise_cases
from test_fp_addresses import cases as fp_address_cases
from test_fp_summary import cases as fp_summary_cases
from test_nan_contract import cases as nan_contracts
from test_chunks import cases as chunk_cases
from test_indexed_write import cases as indexed_write_cases
from test_invariants import cases as invariant_cases
from test_prefix_all import cases as prefix_all_cases
from test_shifted_prefix import cases as shifted_prefix_cases
from test_workspaces import cases as workspace_cases
from test_record_facts import cases as record_facts
from test_field_writes import cases as field_writes
from test_row_borrow import cases as row_borrows
from test_costs import cases as cost_cases
from test_sum_limits import cases as sum_limits
from test_static_prefix import cases as static_members
from test_components import cases as components, EXAMPLE as COMPONENTS
from test_page_capture import cases as page_cases
from test_intervals import controls as interval_cases
from test_cell_evidence import cases as cell_evidence_cases
from test_join_evidence import cases as join_evidence_cases
from test_pattern_facts import cases as pattern_facts
from test_boolean import cases as boolean_cases
from test_logic import cases as logic_cases
from test_saved_flags import cases as saved_flag_cases
from test_condition_flags import cases as condition_flag_cases
from test_flag_identity import cases as identity_cases
from test_flag_cells import cases as flag_cell_cases
from test_flag_joins import cases as flag_join_cases
from test_when_flags import cases as when_flag_cases
from test_difference_order import cases as difference_order_cases
from test_specialize_flags import cases as specialized_flag_cases

EXAMPLES = ROOT / 'examples/systems'


def replay(solver, query, count, entry):
    cfg = solver.Z3_mk_config()
    ctx = solver.Z3_mk_context(cfg)
    solver.Z3_del_config(cfg)
    try:
        replies = solver.Z3_eval_smtlib2_string(ctx, query.encode('ascii')).decode('ascii').split()
        expected = (['sat'] if entry else []) + ['unsat'] * count
        require(replies == expected, f'proof replies {replies} != {expected}')
    finally:
        solver.Z3_del_context(ctx)


def check_index_selection(solver):
    """Compare the old selector with direct reads for arbitrary current cells."""
    for word in (32, 64):
        for width in (32, 64):
            bits = f'(_ BitVec {word})'
            lines = ['(set-logic QF_BV)', '(set-option :timeout 5000)']
            term = f'(_ bv0 {word})'
            for i in range(64):
                lines.append(f'(declare-const cell{i} {bits})')
                term = f'(ite (= k (_ bv{i} {width})) cell{i} {term})'
                lines.append(f'(define-fun select{i} ((k (_ BitVec {width}))) {bits} {term})')
                differences = ' '.join(
                    f'(distinct (select{i} (_ bv{k} {width})) cell{k})' for k in range(i + 1)
                )
                lines.append(f'(push 1) (assert (or {differences})) (check-sat) (pop 1)')
            replay(solver, '\n'.join(lines) + '\n', 64, False)
    print('PASS indexed reads: 256 UNSAT checks covering 8320 index, extent and width combinations')


def cases():
    from test_result_product import result_cases

    yield from result_cases()
    yield from family_cases()
    yield from computed_cases()
    yield from named_cases()
    yield from call_cases()
    yield from loop_cases()
    yield from shifted_cases()
    yield from value_cases()
    yield from when_cases()
    yield from module_cases()
    yield from owner_cases()
    yield from borrow_matrix()
    yield from retry_cases()
    yield from depth_cases()
    yield from product_cases()
    for width in (32, 64):
        yield from division_cases(width)
        yield from signed_cases(width)
        yield from order_cases(width)
        yield from fp_cases(width)
    yield SCALE, 'OK'
    yield DIVISION.read_text(encoding='ascii'), 'OK'
    yield SIGNED.read_text(encoding='ascii'), 'OK'
    yield FLOATING.read_text(encoding='ascii'), 'OK'
    yield from conversion_cases()
    yield CONVERSIONS.read_text(encoding='ascii'), 'OK'
    yield from fp_exit_cases()
    yield from unwritten_cases()
    yield from precision_cases()
    yield from angle_cases()
    yield from front_cases()
    yield from block_cases()
    yield from internal_cases()
    yield from edit_block_cases()
    yield from slice_cases()
    yield from buffer_cases()
    yield from fp_cast_cases()
    yield from fp_pointwise_cases()
    yield from fp_address_cases()
    yield from fp_summary_cases()
    yield from nan_contracts()
    yield from chunk_cases()
    yield from indexed_write_cases()
    yield from invariant_cases()
    yield from prefix_all_cases()
    yield from shifted_prefix_cases()
    yield from workspace_cases()
    yield from record_facts()
    yield from field_writes()
    yield from row_borrows()
    yield from cost_cases()
    yield from sum_limits()
    yield from static_members()
    yield from components()
    yield from page_cases()
    yield from interval_cases()
    yield from cell_evidence_cases()
    yield from join_evidence_cases()
    yield from pattern_facts()
    yield from boolean_cases()
    yield from logic_cases()
    yield from saved_flag_cases()
    yield from condition_flag_cases()
    yield from identity_cases()
    yield from flag_cell_cases()
    yield from flag_join_cases()
    yield from when_flag_cases()
    yield from difference_order_cases()
    yield from specialized_flag_cases()
    for path in sorted(EXAMPLES.glob('*.aid')):
        yield path.read_text(encoding='ascii'), 'OK'
    address = (EXAMPLES / 'address.aid').read_text(encoding='ascii')
    for start, new, code in [
        ('q.base = start', 'q.base = end', 'E72'),
        ('last: BusAddr', 'last: PhysAddr', 'E55'),
        ('raw(start) + bytes', 'raw(start) + 1', 'E72'),
        ('let end: PhysAddr', 'let end: BusAddr', 'E58'),
        ('raw(q.limit)', 'code(q.limit)', 'E58'),
        ('at 24', 'at 4', 'E57'),
        ('at 24', 'at 0xffff_ffff_ffff_ffff', 'E57'),
        ('align=16', 'align=0', 'E56'),
    ]:
        require(start in address, 'missing address mutation')
        yield address.replace(start, new), code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--serial', action='store_true', help='run the Rust comparison profiles one at a time')
    args = parser.parse_args()
    if args.serial and not args.rust:
        parser.error('--serial requires --rust')
    corpus = Corpus()
    for src, want in cases():
        try:
            corpus.record(src)
        except AidError as err:
            require(err.code == want, f'{err} but expected {want} in {src}')
        else:
            require(want == 'OK', f'missed {want} in {src}')
    print(f'PASS system programs: {len(corpus.cases)} cases, {dict(corpus.codes)}', flush=True)
    if args.rust:
        profiles = [OUT / mode / 'examples/check_corpus' for mode in ('debug', 'release')]
        if args.serial:
            for binary in profiles:
                corpus.compare(binary, batch_size=256)
        else:
            corpus.compare_pair(*profiles, batch_size=256)
        check_files([RUST])
        print('PASS Rust multi-file source locations and protected dependencies',flush=True)
    solver = z3_api()
    if args.rust:
        check_index_selection(solver)
    for path in [*sorted(EXAMPLES.glob('*.aid')), DIVISION, SIGNED, FLOATING, CONVERSIONS, INVERSE, COMPONENTS]:
        module, proofs = compile_with_proofs(path.read_text(encoding='ascii'))
        if args.rust and proofs:
            result = subprocess.run(
                [RUST, 'prove', path], text=True, capture_output=True, check=True, timeout=40
            )
            rust = json.loads(result.stdout)
            refs = [(item['procedure'], item['conditions']) for item in rust]
            require(refs == [(module.source_name(p.procedure), p.conditions) for p in proofs], 'mismatched proof counts')
            keys = ('entry_requirements', 'call_checks', 'entry_sat')
            for item, proof in zip(rust, proofs, strict=True):
                summary = proof.summary()
                for key in keys:
                    require((key in item) == (key in summary) and type(item.get(key)) is type(summary.get(key))
                            and item.get(key) == summary.get(key), f'{path.name} {proof.procedure}: {key}')
        for proof in proofs:
            entry = bool(module.procs[proof.procedure].requires)
            replay(solver, proof.query, proof.conditions, entry)
            if args.rust:
                query = subprocess.check_output(
                    [RUST, 'prove', path, '--proc', module.source_name(proof.procedure), '--format', 'smt2'],
                    text=True,
                    timeout=40,
                )
                replay(solver, query, proof.conditions, entry)
            print(
                f'PASS system proof replay {proof.procedure}: {proof.conditions} claims, '
                f'{proof.call_checks} call checks, {1 + int(args.rust)} encodings',
                flush=True,
            )


if __name__ == '__main__':
    main()
