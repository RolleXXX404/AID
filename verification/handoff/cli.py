"""Experimental proof of declared transfers between calls in one finite adapter plan."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from aidllvm import TARGETS
from mutation_model import Inconclusive
from solver_bridge import SolverError

from .adapter import exit_codes, read_entry
from .plan import analyze
from .report import finish, options


def main(argv):
    parser = argparse.ArgumentParser(prog='aidc.py handoff', description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument(
        '--adapter-c', type=Path, help='check the compiled C11 handoff entry against the plan'
    )
    parser.add_argument(
        '--exit-code',
        metavar='LABEL=VALUE',
        action='append',
        default=[],
        help='distinct u32 adapter return for each stop (repeat for every label)',
    )
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument(
        '--rust', action='store_true', help='check original and derived obligations with both frontends'
    )
    options(parser)
    args = parser.parse_args(argv)
    if bool(args.adapter_c) != bool(args.exit_code):
        parser.error('--adapter-c requires --exit-code for every stop, and vice versa')
    try:
        report = analyze(
            args.source.read_text(encoding='utf-8'),
            args.plan.read_text(encoding='utf-8'),
            target=args.target,
            rust=args.rust,
            adapter=read_entry(args.adapter_c) if args.adapter_c else None,
            exits=exit_codes(args.exit_code),
        )
        finish(args, report)
        if args.json or args.replay:
            extra = ''
            if 'adapter' in report:
                extra = f', C adapter {report["adapter"]["binding"]["status_edges"]} status edges'
            print(
                f'{report["status"]} {report["flow"]["links"]} links, {report["flow"]["words"]} words{extra}'
            )
        else:
            print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
        return 1 if report['status'] == 'counterexample' else 0
    except (Inconclusive, SolverError, subprocess.TimeoutExpired, RecursionError) as error:
        print(f'UNKNOWN {error}', file=sys.stderr)
        return 2
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, OSError) as error:
        print(f'invalid handoff: {error}', file=sys.stderr)
        return 1
