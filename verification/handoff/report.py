"""Deterministic local scenario reports. Rebuild all obligations on replay."""

import json
from pathlib import Path


def options(parser):
    paths = parser.add_mutually_exclusive_group()
    paths.add_argument('--json', type=Path, help='save a new deterministic report')
    paths.add_argument('--replay', type=Path, help='rebuild the scenario and compare the entire report')


def finish(args, summary):
    data = (json.dumps(summary, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    if args.replay:
        if data != args.replay.read_bytes():
            raise ValueError('recomputed transfer report does not match stored evidence')
        print('PASS exact replay including inputs, bindings, outcomes and traces')
    if args.json:
        with args.json.open('xb') as out:
            out.write(data)
