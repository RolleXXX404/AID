"""Bind a frame and a slice of the history to the same accepted tick.

Prepare a new local copy of the external case. Its scripts and assets are
never imported into the language repository.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import TARGETS
from bundle import generate
from check import compile_with_proofs
from library.finite import Field, Limits, Model, Move, explore, replay
from objectinfo import require
from proof_profile import Session
from sumsq import require_sumsq
from syntax import AidError
from verification.frontend import RUST, checked_ir
from verification.serpent import application, contents
from verification.serpent_frames import EXPORTS, replace_pair
from verification.serpent_host import prepare, x86
from verification.serpent_origin import protect
from verification.serpent_state import Board, DIRS


def substitute(text, before, after):
    require(text.count(before) == 1, 'ambiguous edit')
    return text.replace(before, after)


def add_claims(text, name, rules):
    begin = text.index('proc ' + name + '(')
    stop = text.index('\n    ] {', begin)
    return text[:stop] + ',\n        ' + ',\n        '.join(rules) + text[stop:]


def variant(text):
    _, frame, saved = replace_pair(text)
    start = saved.index('internal proc archive(')
    loop = saved.index('    for i in 0..n limit CELLS', start)
    signature = saved[start : saved.index('    requires [', start)]
    signature = substitute(signature, 'base:u32', 'page:u32')
    rules = """    requires [page < 16, n <= CELLS]
    ensures [
        result == 0,
        n == 0 => unwritten(tape),
        all j in 0..n limit CELLS { tape[page*CELLS + j] == body[j] },
        all k in 0..TAPE limit TAPE {
            k < page*CELLS || k >= page*CELLS + n => tape[k] == old(tape[k])
        }
    ] {
    let base = page * CELLS;
"""
    code = saved[:start] + signature + rules + saved[loop:]
    code = substitute(code, '&mut clock.tape, page * CELLS, length', '&mut clock.tape, page, length')
    code = protect(code)
    frame_at = 'clock.history[(ticket & 15)]'
    others = 'clock.history[other]'
    base = '(ticket & 15)*CELLS'
    capture = [
        *(f'result < 64 => {frame_at}.{k} == old(s.{k})' for k in frame.copied),
        *(
            f'result < 64 => all other in 0..16 limit 16 {{ other != (ticket & 15) => '
            f'{others}.{k} == old({others}.{k}) }}'
            for k in frame.copied
        ),
        f'result < 64 => all j in 0..old(s.size) limit CELLS {{ clock.tape[{base}+j] == old(w.body[j]) }}',
        f'result < 64 => all k in 0..TAPE limit TAPE {{ (k < {base} || k >= {base}+old(s.size)) '
        '=> clock.tape[k] == old(clock.tape[k]) }',
        'result < 64 => all j in 0..383 limit 383 { j+1 < s.size => w.body[j+1] == old(w.body[j]) }',
        'result < 64 => all k in 0..CELLS limit CELLS { k >= s.size => w.body[k] == old(w.body[k]) }',
    ]
    restore = [
        f'result > 0 => s.{k} == clock.history[(s.tick & 15)].{k}' for k in frame.copied if k != 'score'
    ]
    restore.append('result > 0 => s.gateA == old(s.gateA) && s.gateB == old(s.gateB)')
    require(len(capture) == 30 and len(restore) == 13, 'changed partition')
    return add_claims(add_claims(code, 'tick', capture), 'turnBack', restore)


def corruptions():
    frame = 'remember(&s, &mut clock.history, page)'
    tape = 'archive(&w.body, &mut clock.tape, page, length)'
    step = 'advance(&mut w.body, &clock.tape, page, dest, count)'
    restore = 'restore(&mut s, &clock.history, page);'
    yield 'frame-page', frame, frame.replace('page', '(ticket & 14)')
    yield 'tape-page', tape, tape.replace('page', '(ticket & 14)')
    yield 'both-pages', 'let page = ticket & 15;', 'let page = ticket & 14;'
    yield 'short', tape, tape.replace('length', 'length - 1')
    yield 'long', tape, tape.replace('length', 'length + 1')
    yield 'advance-page', step, step.replace('page', '(ticket & 14)')
    yield 'post-restore', restore, restore + ' s.delay = 1;'
    yield 'post-restore-portal', restore, restore + ' s.gateA = 1;'


def original_change(text, label, pattern, replacement):
    if label in ('tape-page', 'short', 'long'):
        pattern = pattern.replace(', page,', ', page * CELLS,')
        replacement = replacement.replace(', page,', ', page * CELLS,').replace(
            '(ticket & 14), length', '(ticket & 14) * CELLS, length'
        )
    return substitute(text, pattern, replacement)


def checked(text):
    module, proofs = compile_with_proofs(text)
    law = require_sumsq(module, ['radius'])
    rows = json.loads(
        subprocess.check_output(
            [RUST, 'prove', '-', '--require-sumsq', 'radius'], input=text.encode(), timeout=210
        )
    )
    expected = [(p.procedure, p.conditions, p.call_checks, p.entry_requirements) for p in proofs]
    require(
        [
            (r['procedure'], r['conditions'], r.get('call_checks', 0), r.get('entry_requirements', 0))
            for r in rows
        ]
        == expected,
        'different obligations',
    )
    require(len(proofs) == 28 and sum(p.conditions for p in proofs) == 292, 'incomplete proof')
    for row in rows:
        if row['procedure'] == 'radius':
            require(row['sumsq'] == law['radius'], 'different fold')
        if row['procedure'] in ('archive', 'tick', 'turnBack', 'prepared', 'hunt', 'radius'):
            print(
                'PASS both',
                row['procedure'],
                row['conditions'],
                'claims',
                row.get('call_checks', 0),
                'call checks',
                flush=True,
            )
    print(
        'PASS both',
        len(proofs),
        'definitions, 292 claims. Python',
        sum(p.query.count('(check-sat') for p in proofs),
        'queries',
        sum(len(p.query) for p in proofs),
        'SMT bytes',
        sha256(text.encode()).hexdigest(),
        flush=True,
    )


def difference(first, second, label):
    """Stop at the very first different reply or 64 KiB state.

    Before the failed transition the two boards are bitwise identical.
    The finite model can retain just the common prefix states.
    """
    require(first.initial == second.initial, 'different initial state')
    actions = (*DIRS, 'rewind')
    horizon = 3
    capacity = sum(len(actions) ** level for level in range(horizon + 1))
    images = [first.initial]
    codes = {first.initial: 0}

    def apply(board, image, action):
        board.load(image)
        if action == 'rewind':
            rc = board.call('turnBack')
        else:
            rc = board.call('tick', DIRS.index(action), board.read()['tick'])
        return rc, board.image()

    def move(state, action):
        left, index = state
        if not left:
            return None
        before = images[index]
        rc, image = apply(first, before, action)
        changed, other = apply(second, before, action)
        fault = 'output' if changed != rc else 'memory' if image != other else None
        if image not in codes:
            require(len(images) < capacity, 'snapshot limit')
            codes[image] = len(images)
            images.append(image)
        return Move((left - 1, codes[image]), fault)

    model = Model(
        (Field('left', 0, horizon + 1), Field('image', 0, capacity)),
        ((horizon, 0),),
        actions,
        move,
        can_stop=lambda state: state[0] == 0,
    )
    result = explore(model, Limits(horizon, capacity, capacity * len(actions), capacity))
    require(
        result.status == 'violation' and result.trace.failure.label in ('output', 'memory'),
        f'{label} did not differ',
    )
    replay(model, result.trace)
    before = images[result.trace.states[-2][1]]
    last = result.trace.actions[-1]
    rc, left = apply(first, before, last)
    other, right = apply(second, before, last)
    diff = next((k for k in range(0, len(left), 4) if left[k : k + 4] != right[k : k + 4]), None)
    region = None
    if diff is not None:
        name = max(
            (name for name, addr in first.address.items() if addr - first.base <= diff),
            key=first.address.get,
        )
        region = dict(
            name=name,
            offset=diff - (first.address[name] - first.base),
            words=[int.from_bytes(b[diff : diff + 4], 'little') for b in (left, right)],
        )
    print(
        json.dumps(
            dict(
                edit=label,
                initial=[0, 12831],
                actions=result.trace.actions,
                depth=result.depth,
                states=result.states,
                transitions=result.transitions,
                attempts=result.attempts,
                peak=result.queue_peak,
                returns=[rc, other],
                first_difference=region,
                sha256=[sha256(b).hexdigest() for b in (left, right)],
            ),
            separators=(',', ':'),
        ),
        flush=True,
    )


def controls(original, changed, folder):
    reference = Board(original, folder, 'baseline')
    clauses = (10, 36, 10, 36, 37, 38, 20, 21)
    for (label, before, after), clause in zip(corruptions(), clauses, strict=True):
        # The original contract must still prove on both frontends. Execute
        # only that checked version, never a procedure rejected with E72.
        old = original_change(original, label, before, after)
        mutant = Board(old, folder, label)
        difference(reference, mutant, label)
        new = substitute(changed, before, after)
        try:
            compile_with_proofs(new)
        except AidError as ex:
            require(ex.code == 'E72', str(ex))
            pos = ex.token.line, ex.token.col
            py = ex.counterexample
        else:
            raise ValueError(f'not caught: {label}')
        r = subprocess.run(
            [RUST, 'prove', '-', '--require-sumsq', 'radius', '--diagnostic-format=json'],
            capture_output=True,
            input=new.encode(),
            timeout=210,
        )
        require(r.returncode == 1 and not r.stdout, 'expected Rust rejection')
        error = json.loads(r.stderr)
        require((error['code'], error['line'], error['column']) == ('E72', *pos), 'different Rust failure')
        for witness in (py, error['counterexample']):
            require(witness['cause'] == 'false' and witness['condition'] == clause, 'unexpected clause')
        print('PASS both', label, 'original 230 claims, changed E72 clause', clause, 'at', *pos, flush=True)


def check_exports(module, files, inputs, target):
    previous = inputs[f'build/{target}/abi.json']
    compare(module, previous)
    original = json.loads(previous)
    current = json.loads(files['abi.json'])
    require(original['target'] == current['target'], 'physical target changed')
    for before, after in zip(original['procedures'], current['procedures'], strict=True):
        symbol = before['symbol']
        added = {'tick': 30, 'turnBack': 13}.get(symbol, 0)
        old = before.get('ensures', [])
        new = after.get('ensures', [])
        require(
            after['symbol'] == symbol and old == new[: len(old)] and len(new) == len(old) + added,
            f'{symbol}: original postconditions lost or unexpected new claims',
        )
    if target != 'wasm32':
        # C renders every postcondition as a comment. Verify all of them
        # and the derived include guard separately from the declarations.
        def declarations(header, document):
            lines = header.split(b'\n')
            require(lines[-2:] == [b'#endif', b''], 'unterminated header')
            contents = lines[2:-2]
            stamp = sha256(b'\n'.join(contents)).hexdigest()[:16].upper()
            name = b'AID_HEADER_' + stamp.encode()
            require(lines[:2] == [b'#ifndef ' + name, b'#define ' + name], 'wrong include guard')
            expected = [
                f'/* ensures {s} */'.encode() for p in document['procedures'] for s in p.get('ensures', [])
            ]
            require(
                [line for line in contents if line.startswith(b'/* ensures ')] == expected,
                'header postconditions do not match ABI document',
            )
            return [line for line in contents if not line.startswith(b'/* ensures ')]

        header = interface(module, 'c').encode()
        before = inputs[f'build/{target}/module.h']
        require(header.count(b'/* ensures ') == before.count(b'/* ensures ') + 43, 'header annotations')
        require(
            declarations(header, current) == declarations(before, original), 'external declarations changed'
        )
    print(
        'PASS',
        target,
        'logical ABI, physical target, all earlier public postconditions + 43 new',
        flush=True,
    )


def machine(source, code, folder):
    # Rebuild from source and compare against supplied bytes as data only.
    inputs = {str(p): v for p, v in contents(source) if p.parts[0] == 'build'}
    prepare(source, folder)
    (folder / 'src/temple.aid').write_text(code, encoding='utf-8')
    for target in TARGETS:
        module, ps = compile_with_proofs(code, target)
        require(sum(p.conditions for p in ps) == 292, 'incomplete variant proof')
        require_sumsq(module, ['radius'])
        ir = checked_ir(code, module, True, require_sumsq=['radius'])
        files, _ = generate(
            module,
            code.encode(),
            3,
            target != 'wasm32',
            no_builtins=True,
            require_sumsq=['radius'],
            wasm_export=EXPORTS if target == 'wasm32' else (),
        )
        require(files['raw.ll'] == ir.encode(), 'raw IR changed during build')
        path = folder / 'build' / target
        path.mkdir(parents=True)
        for k in ('module.o', 'abi.json', 'module.wasm'):
            if k in files:
                (path / k).write_bytes(files[k])
        if target == 'x86_64':
            x86_object = files['module.o']
        check_exports(module, files, inputs, target)
        before = inputs[f'build/{target}/module.o']
        print(
            'PASS O3',
            target,
            'objects',
            len(before),
            len(files['module.o']),
            'identical',
            before == files['module.o'],
            sha256(files['module.o']).hexdigest(),
            flush=True,
        )
    subprocess.run([sys.executable, '-B', 'tools/cross.py'], cwd=folder, check=True, timeout=240)
    commands = (folder / 'reports/commands.json').read_bytes()
    # This digest binds the names, argument lists, results and SHA-256
    # of each state to the original game, not only to a new native run.
    trace = 'c19dd17242f325a791de84dfe937f1bfc309c020ef35658a5f9cef6b84ac3319'
    require(
        sha256(commands).hexdigest() == trace and len(json.loads(commands)) == 1360, 'changed event stream'
    )
    x86(source, folder, expected=x86_object)
    print('PASS full 1360 calls, including memory after each call, original stream', trace, flush=True)
    subprocess.run(
        [
            sys.executable,
            '-B',
            'tools/replay.py',
            'tests/demo.json',
            'tests/branch.json',
            'tests/movie.json',
        ],
        cwd=folder,
        check=True,
        timeout=180,
    )
    subprocess.run([sys.executable, '-B', 'tools/scenarios.py'], cwd=folder, check=True, timeout=180)
    current = json.loads((folder / 'reports/scenarios.json').read_text())
    reference = next(v for p, v in list(contents(source)) if p.as_posix() == 'reports/scenarios.json')
    require(current == json.loads(reference), 'different scenario results')
    print('PASS independent game scenarios unchanged', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--mode', choices=('all', 'proof', 'controls', 'machine'), default='all')
    parser.add_argument(
        '--out', type=Path, help='write the proven variant to a new file outside the source snapshot'
    )
    args = parser.parse_args()
    if args.out:
        require(
            not args.out.resolve().is_relative_to(args.source.resolve()),
            'leave the supplied case unchanged',
        )
    original, _ = application(args.source)
    with Session(), TemporaryDirectory() as work:
        changed = variant(original)
        checked(changed)
        if args.mode in ('controls', 'all'):
            controls(original, changed, Path(work))
        if args.mode in ('machine', 'all'):
            machine(args.source, changed, Path(work) / 'variant')
        if args.out:
            with args.out.open('x', encoding='utf-8') as stream:
                stream.write(changed)


if __name__ == '__main__':
    main()
