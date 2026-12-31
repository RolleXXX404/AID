"""Separate a producer's coordinate obligations from the consumer's reduction law."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from abi import interface
from aidllvm import TARGETS
from bundle import generate
from check import compile_source, compile_with_proofs
from objectinfo import require
from proof_profile import Session
from sumsq import require_sumsq
from syntax import AidError
from verification.frontend import RUST, checked_ir
from verification.serpent import application, changed, contents

# This relation is written independently of the two assignments under test.
WRAPPER = """fn prepared(d:loan buffer<f32,2>, start:u32, finish_at:u32) -> f32
    uses [fp, read(d)]
    requires [
        equal_or_both_nan(d[0], f32(finish_at % 24) - f32(start % 24)),
        equal_or_both_nan(d[1], f32(finish_at / 24) - f32(start / 24))
    ] = radius(&d);

"""
CALL = 'let r2 = radius(&delta);'
EXPORTS = ('start', 'onward', 'tick', 'turnBack', 'route', 'echo')


def protect(source):
    start = source.index('internal proc hunt(')
    require(
        source.count(CALL) == 1 and source.index(CALL) > start and 'fn prepared(' not in source,
        'unexpected transition',
    )
    return (source[:start] + WRAPPER + source[start:]).replace(
        CALL, 'let r2 = prepared(&delta,head,enemy);'
    )


def refused(text, code, number=None):
    try:
        m = compile_source(text)
        require_sumsq(m, ['radius'])
    except AidError as ex:
        require(ex.code == code, f'Python expected {code}, got {ex}')
        pos = ex.token.line, ex.token.col
        py = getattr(ex, 'counterexample', None)
    else:
        raise ValueError(f'Python accepted {code} control')
    r = subprocess.run(
        [RUST, 'prove', '-', '--diagnostic-format=json', '--require-sumsq', 'radius'],
        input=text.encode(),
        capture_output=True,
        timeout=210,
    )
    require(r.returncode == 1 and not r.stdout, 'expected Rust rejection')
    err = json.loads(r.stderr)
    require((err['code'], err['line'], err['column']) == (code, *pos), f'Rust refusal {err["code"]}')
    if number is not None:
        for record in (py, err['counterexample']):
            require(
                record['condition'] == number
                and record['callee'] == 'prepared'
                and record['cause'] == 'false',
                'incorrect origin failure',
            )
            require({'start', 'finish_at'} <= set(record['arguments']), 'missing call parameters')
    print('PASS both', code, number, pos, 'no emission', flush=True)


def controls(text, edits):
    secured = protect(text)
    module, proofs = compile_with_proofs(secured)
    law = require_sumsq(module, ['radius'])
    rows = json.loads(
        subprocess.check_output(
            [RUST, 'prove', '-', '--require-sumsq', 'radius'], input=secured.encode(), timeout=210
        )
    )
    plan = [(p.procedure, p.conditions) for p in proofs]
    require(
        len(plan) == 28
        and sum(c for _, c in plan) == 233
        and plan == [(r['procedure'], r['conditions']) for r in rows],
        'lost proof',
    )
    require(law['radius'] == next(r['sumsq'] for r in rows if r['procedure'] == 'radius'), 'different fold')
    for proof, row in zip(proofs, rows, strict=True):
        require(
            (proof.entry_requirements, proof.call_checks)
            == (row.get('entry_requirements', 0), row.get('call_checks', 0)),
            f'{proof.procedure}: different number of requirements',
        )
    expected = next(row for row in rows if row['procedure'] == 'prepared')
    caller = next(row for row in rows if row['procedure'] == 'hunt')
    require(expected['entry_requirements'] == 2 and expected['entry_sat'] is True, 'missing coordinate law')
    require(caller['call_checks'] >= 2, 'missing proof of a coordinate')
    print(
        'PASS both prepared entry requirements',
        expected['entry_requirements'],
        'hunt call checks',
        caller['call_checks'],
        'radius elements',
        law['radius']['elements'],
        flush=True,
    )
    print('PASS protected game 28 definitions, 233 obligations and ordered radius', flush=True)
    vertical = edits['wrong-delta']
    wrong = changed(text, vertical)
    print('Second component overwritten with the first projection', flush=True)
    refused(protect(wrong), 'E76', 2)
    print('Same fault, then original projection restored immediately after the call', flush=True)
    repaired = wrong.replace(CALL, CALL + '\n    ' + vertical['before'])
    refused(protect(repaired), 'E76', 2)
    horizontal = vertical['after'].replace('[1]', '[0]')
    require(text.count(horizontal) == 1, 'ambiguous horizontal component')
    print('First component overwritten with the second projection', flush=True)
    refused(protect(text.replace(horizontal, vertical['before'].replace('[1]', '[0]'))), 'E76', 1)
    print('Correct input, repeated first summand inside the checked fold', flush=True)
    refused(protect(changed(text, edits['wrong-axis'])), 'E73')


def machine(root, text):
    expected = {p.parts[1]: v for p, v in contents(root) if p.parts[0] == 'build' and p.name == 'module.o'}
    for target in TARGETS:
        left = compile_source(text, target)
        after = protect(text)
        right = compile_source(after, target)
        require(interface(left, 'target-c') == interface(right, 'target-c'), 'public declarations changed')
        original = checked_ir(text, left, True, require_sumsq=['radius'])
        guarded = checked_ir(after, right, True, require_sumsq=['radius'])
        require(original != guarded and '@' in guarded, 'expected an explicit helper')
        print(target, 'raw IR bytes', len(original), len(guarded), 'identical C ABI', flush=True)
        for level in range(4):
            kw = dict(
                no_builtins=True,
                require_sumsq=['radius'],
                wasm_export=EXPORTS if target == 'wasm32' else (),
            )
            a, _ = generate(left, text.encode(), level, target != 'wasm32', **kw)
            b, _ = generate(right, after.encode(), level, target != 'wasm32', **kw)
            if level == 3:
                require(expected[target] == a['module.o'], 'unexpected source baseline')
            for label, files in [('before', a), ('after', b)]:
                require(
                    files['raw.ll'] == (original if label == 'before' else guarded).encode(),
                    'raw IR mismatch',
                )
            same = [
                key
                for key in ('target.ll', 'module.s', 'module.o', 'module.wasm')
                if key in a and a[key] == b[key]
            ]
            if level:
                required = {'module.o', 'module.s'}
                if target == 'wasm32':
                    required.add('module.wasm')
                require(required.issubset(same), f'{target} O{level} changed optimized code')
            print(
                target,
                level,
                'objects',
                len(a['module.o']),
                len(b['module.o']),
                'same',
                same,
                sha256(a['module.o']).hexdigest(),
                sha256(b['module.o']).hexdigest(),
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--mode', choices=('all', 'controls', 'machine'), default='all')
    args = parser.parse_args()
    text, edits = application(args.source)
    with Session():
        if args.mode != 'machine':
            controls(text, edits)
        if args.mode != 'controls':
            machine(args.source, text)


if __name__ == '__main__':
    main()
