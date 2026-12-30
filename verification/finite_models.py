"""Verify the finite model example in AID, with a second Python oracle and a C11 client."""

from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from finite_check import evaluate
from model import run
from objectinfo import require
from verification.c11 import exercise
from verification.frontend import ROOT, checked_ir
from verification.native import native_target


def exhaustive(module):
    count = bad = 0
    for turn in range(5):
        for saved in range(5):
            for credits in range(3):
                state = dict(turn=turn, saved=saved, credits=credits)
                for command in (0, 1, 2, 2**32 - 1):
                    for op in ('play', 'refund'):
                        expected = state.copy()
                        if command == 0 and turn < 4:
                            expected.update(saved=turn, turn=turn + 1)
                        if command == 1 and saved < turn and credits:
                            expected.update(turn=saved, credits=credits - int(op == 'play'))
                        out = run(module, op, [state.copy(), command])
                        require(
                            out['objects']['s'] == expected and out['result'] == int(expected == state),
                            f'wrong step {op} {command} {state}',
                        )
                        if out['result']:
                            require(not any(e[0] == 'store' for e in out['events']), 'disabled write')
                        else:
                            fault = run(module, 'payment', [state.copy(), command, expected.copy()])[
                                'result'
                            ]
                            require(
                                fault == (3 if command == 1 and op == 'refund' else 0), 'wrong payment law'
                            )
                            bad += bool(fault)
                        count += 1
    require(count == 600 and bad == 20, 'incomplete enumeration')
    print('PASS interpreter 600 cases including two disabled codes, 20 violated payment laws')


def main():
    source = ROOT / 'examples/models/rewind.aid'
    raw = source.read_bytes()
    spec = source.with_suffix('.json').read_bytes()
    for step in ('play', 'refund'):
        for cap in (0, 1, 2, 3, 7, 8, 9, 12):
            result = evaluate(raw, spec, rust=True, step=step, overrides={'depth': cap})
            wanted = (
                'unknown'
                if cap < (8 if step == 'play' else 2)
                else 'closed'
                if step == 'play'
                else 'violation'
            )
            require(result['status'] == wanted, f'{step}/{cap} unexpectedly {result["status"]}')
            if wanted == 'violation':
                require(result['trace']['actions'] == ('forward', 'rewind'), 'wrong path')
            print(
                step,
                cap,
                wanted,
                result['depth'],
                result['states'],
                result['transitions'],
                result['attempts'],
                result['queue_peak'],
                flush=True,
            )
    with TemporaryDirectory() as work:
        folder = Path(work)
        for target in TARGETS:
            module = compile_source(raw.decode(), target)
            ir = checked_ir(raw.decode(), module, True)
            if target == 'aarch64':
                exhaustive(module)
            (folder / 'finite.h').write_text(interface(module, 'target-c'), encoding='ascii')
            for level in range(4):
                obj = folder / 'checked.o'
                obj.write_bytes(emit_bundle(ir, target, level, no_builtins=True)['obj'])
                exercise(
                    folder, target, [obj], True, native_target(), driver=Path(__file__).with_suffix('.c')
                )
                print(
                    'PASS',
                    target,
                    f'O{level}',
                    600,
                    'cases',
                    len(obj.read_bytes()),
                    sha256(obj.read_bytes()).hexdigest(),
                    flush=True,
                )


if __name__ == '__main__':
    main()
