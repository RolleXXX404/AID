"""Replace only the two manual snapshot procedures by checked projections."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from library.frames import generate
from objectinfo import require
from proof_profile import Session
from sumsq import require_sumsq
from syntax import AidError
from verification.frontend import RUST, checked_ir
from verification.serpent import application, contents
from wasm_host import select

KEEP = ('mode', 'room', 'phase', 'crash', 'tick', 'gateA', 'gateB', 'goal', 'charges', 'saved')
EXPORTS = ('start', 'onward', 'tick', 'turnBack', 'route', 'echo')


def replace_pair(text):
    schema = text[: text.index('fn steer(')]
    frame = generate(
        schema,
        state='Game',
        frame='Frame',
        pages=16,
        keep=KEEP,
        save='remember',
        restore='restore',
        rust=True,
    )
    require(len(frame.copied) == 13 and frame.kept == KEEP, 'field policy changed')
    start = text.index('internal proc remember(')
    stop = text.index('proc turnBack(')
    combined = text[:start] + frame.helpers + '\n' + text[stop:]
    print(
        'PASS 13 copied and 10 kept, 16 pages. Original and generated bodies with contracts:',
        len(text[start:stop].encode()),
        len(frame.helpers.encode()),
        'bytes',
        flush=True,
    )
    return schema, frame, combined


def controls(schema, frame):
    edits = [
        ('wrong-page', 'frames[page].score = s.score;', 'frames[0].score = s.score;'),
        ('source-field', 'frames[page].score = s.score;', 'frames[page].score = s.size;'),
        ('other-page', 'frames[page].score = s.score;', 'frames[0].score=0;frames[page].score = s.score;'),
        ('load-same-slot', 's.score = frames[page].score;', 's.score = frames[0].score;'),
        ('refund', 's.score = frames[page].score;', 's.charges=2; s.score = frames[page].score;'),
        ('reset-phase', 's.score = frames[page].score;', 's.phase=0; s.score = frames[page].score;'),
    ]
    text = schema + '\n' + frame.helpers + '\n' + frame.round_trip
    for label, before, after in edits:
        require(text.count(before) == 1, 'ambiguous edit')
        source = text.replace(before, after)
        try:
            compile_source(source)
        except AidError as ex:
            code = ex.code
            where = ex.token.line, ex.token.col
            require(code == 'E72', f'{label}: {ex}')
        else:
            raise ValueError(f'accepted {label}')
        response = subprocess.run(
            [RUST, 'raw', '-', '--diagnostic-format=json'],
            input=source.encode(),
            capture_output=True,
            timeout=60,
        )
        require(response.returncode == 1 and not response.stdout, 'Rust emitted an invalid helper')
        err = json.loads(response.stderr)
        require((err['code'], err['line'], err['column']) == (code, *where), 'different diagnostic')
        print('PASS both', label, code, *where, flush=True)


def machine(original, updated, root):
    expected = {p.parts[1]: v for p, v in contents(root) if p.parts[0] == 'build' and p.name == 'module.o'}
    for target in TARGETS:
        left, old = compile_with_proofs(original, target)
        right, new = compile_with_proofs(updated, target)
        values = []
        for code, m, proofs, count in [(original, left, old, 230), (updated, right, new, 246)]:
            require_sumsq(m, ['radius'])
            require(len(proofs) == 27 and sum(p.conditions for p in proofs) == count, 'wrong proof count')
            values.append(checked_ir(code, m, True, require_sumsq=['radius']))
            print(
                target,
                count,
                'claims',
                sum(len(p.query) for p in proofs),
                'SMT bytes',
                sum(p.query.count('(check-sat') for p in proofs),
                'queries',
                flush=True,
            )
        require(
            values[0] == values[1] and interface(left, 'target-c') == interface(right, 'target-c'),
            'IR or public interface changed',
        )
        exports = select(left, EXPORTS) if target == 'wasm32' else ()
        if exports:
            require(exports == select(right, EXPORTS), 'different exports')
        for level in range(4):
            a, b = [emit_bundle(ir, target, level, no_builtins=True, wasm_exports=exports) for ir in values]
            require(a == b, 'different IR/assembly/object')
            if level == 3:
                require(expected[target] == a['obj'], 'different baseline')
            print(
                'PASS', target, level, 'identical', len(a['obj']), sha256(a['obj']).hexdigest(), flush=True
            )
    report = json.loads(
        subprocess.check_output(
            [RUST, 'prove', '-', '--require-sumsq', 'radius'], input=updated.encode(), timeout=210
        )
    )
    require(sum(t['conditions'] for t in report) == 246 and len(report) == 27, 'Rust proof plan')
    print('PASS Rust 246 claims, including preserved fields and untouched pages')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    original, _ = application(args.source)
    with Session():
        schema, frame, updated = replace_pair(original)
        controls(schema, frame)
        machine(original, updated, args.source)


if __name__ == '__main__':
    main()
