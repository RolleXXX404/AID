"""Verify the complete Mosaic pixel program at two schedules on all backends."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_with_proofs
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from verification.frontend import RUST
from verification.mosaic import case, MANIFEST


def run(text, size):
    data = {}
    with group_claims(size), Session() as session:
        for target in TARGETS:
            session.target = target
            module, proofs = compile_with_proofs(text, target)
            raw = module.ir
            rust = subprocess.run(
                [RUST, 'raw', '-', '--target', target, '--group-claims', str(size)],
                input=text.encode(),
                capture_output=True,
                timeout=360,
            )
            require(
                rust.returncode == 0 and not rust.stderr and rust.stdout == raw.encode(),
                f'{target}: Rust and Python disagree or inconclusive: {rust.stderr[:200]!r}',
            )
            checks = [p.query.count('(check-sat') for p in proofs]
            require(
                [p.conditions for p in proofs] == [64, 136, 65]
                and checks == ([64, 136, 65] if size == 1 else [8, 17, 9]),
                'changed schedule',
            )
            products = [emit_bundle(raw, target, opt) for opt in range(4)]
            data[target] = (
                raw,
                interface(module),
                [p.query.split('(push 1)')[0] for p in proofs],
                products,
            )
            print(
                f'PASS {target} group {size}: {sum(checks)} checks, IR {sha256(raw.encode()).hexdigest()}',
                flush=True,
            )
    return data


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    args = parser.parse_args()
    text = case(args.project)('aid/pixels.aid')
    print('Mosaic SHA256SUMS', MANIFEST, flush=True)
    left = run(text, 1)
    right = run(text, 8)
    require(left == right, 'changed compiler output on a different proof schedule')
    print(
        'PASS 4 ABIs, 4 raw IR pairs, complete obligation definitions, 16 identical IR, assembly and object triples'
    )


if __name__ == '__main__':
    main()
