"""Build a separate experimental ABI for checked, strided, read-only windows."""

import argparse
from pathlib import Path
import subprocess
import sys

from aidllvm import SIMD_FEATURES, TARGETS
from loopir import POLICIES, Selection
from solver_bridge import Unknown

from .compiler import publish


def main(argv):
    parser = argparse.ArgumentParser(prog='aidc.py window', description=__doc__, allow_abbrev=False)
    parser.add_argument('source', type=Path)
    parser.add_argument('--window', metavar='PROC.ARG=ROWSxCOLUMNS', action='append', required=True)
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument('--loops', choices=POLICIES, default='expand')
    parser.add_argument('--loop-at', action='append', default=[], metavar='SITE=POLICY')
    parser.add_argument('--simd', nargs='?', const='auto', choices=('auto', *SIMD_FEATURES))
    parser.add_argument('-O', type=int, choices=range(4), default=2)
    parser.add_argument('-o', '--out', type=Path, required=True, metavar='NEW_DIRECTORY')
    args = parser.parse_args(argv)
    try:
        policy = Selection.parse(args.loops, args.loop_at) if args.loop_at else args.loops
        report = publish(
            args.out,
            args.source.read_bytes(),
            args.window,
            target=args.target,
            opt=args.O,
            loops=policy,
            simd=args.simd,
        )
    except Unknown as exc:
        print(f'E74: window verification {exc}', file=sys.stderr)
        return 1
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as exc:
        print(f'{args.source}: {exc}', file=sys.stderr)
        return 1
    print(
        f'{args.target} O{args.O} | {len(report["procedures"])} window entries, '
        f'{len(report["address_proofs"])} checked layouts | {args.out}'
    )
    return 0
