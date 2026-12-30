"""Experimental proof of declared transfers between calls in one finite adapter plan."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

from aidllvm import TARGETS
from mutation_model import Inconclusive
from solver_bridge import SolverError

from .plan import analyze
from .report import finish, options


def main(argv):
    parser = argparse.ArgumentParser(prog='aidc.py handoff', description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument(
        '--rust', action='store_true', help='check original and derived obligations with both frontends'
    )
    options(parser)
    args = parser.parse_args(argv)
    try:
        report = analyze(
            args.source.read_text(encoding='utf-8'),
            args.plan.read_text(encoding='utf-8'),
            target=args.target,
            rust=args.rust,
        )
        finish(args, report)
        if args.json or args.replay:
            print(f'{report["status"]} {report["flow"]["links"]} links, {report["flow"]["words"]} words')
        else:
            print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
        return 1 if report['status'] == 'counterexample' else 0
    except (Inconclusive, SolverError, subprocess.TimeoutExpired, RecursionError) as error:
        print(f'UNKNOWN {error}', file=sys.stderr)
        return 2
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, OSError) as error:
        print(f'invalid handoff: {error}', file=sys.stderr)
        return 1
