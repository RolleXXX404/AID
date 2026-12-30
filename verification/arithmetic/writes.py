"""Check unwritten effects and a restore that final-value equality permits."""

import argparse
from pathlib import Path
import subprocess

from aidllvm import TARGETS, emit_bundle
from check import compile_source, compile_with_proofs
from model import run
from objectinfo import require
from postcheck import group_claims
from verification.arithmetic.horizon import reject, source, standalone
from verification.frontend import ROOT, RUST, checked_ir


def add_claim(text):
    before, sep, after = text.partition('] {')
    require(sep and 'ensures [' in before, 'missing postconditions')
    return before.rstrip() + ',\n        result != Launch.Ready => unwritten(ray)\n    ' + sep + after


def restore(text):
    needle = 'return Launch.BadStep;'
    require(needle in text, 'missing early return')
    return text.replace(needle, '{let saved=ray.u;ray.u=0.0;ray.u=saved;return Launch.BadStep;}', 1)


def prove(text, proc):
    for group in (1, 8):
        with group_claims(group):
            module, proofs = compile_with_proofs(text)
        proof = next(p for p in proofs if p.procedure == proc)
        rs = subprocess.check_output(
            [RUST, 'prove', '-', '--proc', proc, '--format', 'smt2', f'--group-claims={group}'],
            input=text.encode(),
            timeout=60,
        )
        expected = [b'unsat'] * ((proof.conditions + group - 1) // group)
        for data in (proof.query.encode(), rs):
            standalone(data, expected)
        print(
            f'PASS {proc} group {group} {proof.conditions} claims, {len(expected)} requests, '
            f'Python {len(proof.query)} bytes, Rust {len(rs)} bytes',
            flush=True,
        )
    return module


def compare(original, strong, targets):
    for target in targets:
        outputs = []
        for text in [original, strong]:
            m = compile_source(text, target, loops='keep')
            outputs.append(checked_ir(text, m, True))
        a, b = outputs
        require(a == b, 'proof introduced an executable operation')
        for opt in range(4):
            require(emit_bundle(a, target, opt) == emit_bundle(b, target, opt), 'object changed')
        print(f'PASS {target} O0-O3 equal IR, assembly and object', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('horizon', type=Path, nargs='?')
    args = parser.parse_args()
    text = (ROOT / 'examples/systems/unwritten.aid').read_text('ascii')
    m = prove(text, 'accept')
    for history in ([0] * 4, [0, 0, 0, 3], [2]):
        result = run(m, 'accept', [{'reads': history}, [2, 3]])
        writes = [x for x in result['events'] if x[0] == 'store']
        require(len(writes) == int(bool(history[-1])), 'store does not agree with the history')
    plain = text[: text.index('ensures')] + '{' + text.split('] {', 1)[1]
    compare(plain, text, [t for t in TARGETS if t != 'wasm32'])
    if args.horizon:
        full = source(args.horizon, 'rays')
        prove(add_claim(full), 'launch')
        compare(full, add_claim(full), TARGETS)
        observed = restore(source(args.horizon, 'guarded'))
        m = prove(observed, 'launch')
        args = [1.0, 0.0, dict.fromkeys(('u', 'v', 'c', 's', 'dc', 'ds', 'h', 'phi'), 17.0)]
        result = run(m, 'launch', args)
        writes = [event for event in result['events'] if event[0] == 'store']
        require(
            result['result'] == 2 and result['objects']['ray'] == args[2] and len(writes) == 2,
            'restore mismatch',
        )
        for group in (1, 8):
            reject(add_claim(observed), group)
        print(
            'PASS restored output accepted by value comparison, 2 executed writes, E72 with unwritten in both compilers and both groups',
            flush=True,
        )


if __name__ == '__main__':
    main()
