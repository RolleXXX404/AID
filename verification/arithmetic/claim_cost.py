"""Compare complete compiler queries from pinned local inputs. Never time a partial proof as a success."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from objectinfo import require
from verification.frontend import ROOT
from verification.local_control import BEFORE_PLANS, extract, release

CASES = (
    (
        'AID-Ark-1.0/experiments/catalogue.aid',
        '742a0eb5d2f599a9226bf4f35d1d0c54101ba489bd3ad05d4251f4b8608f3a0a',
        'catalogue',
        (8,),
    ),
    (
        'AID-Ark-1.0/experiments/zero-fill.aid',
        '52938e7ba57a22d47c7e9ae10464538353605ad4930e831356a56557805a98ef',
        'catalogue',
        (8,),
    ),
    (
        'AID-Strata/aid/fleet.aid',
        'd7db1c0a9f1ade8e6e3a589d43571a24a5aeba70da25af5b2c0c840c829a3b62',
        'str_advance',
        (8, 1),
    ),
    (
        'AID-Strata/aid/stream.aid',
        '22b298db69b6185388ee20af2ee5acf56060c9a47f8904880b1bd93e8efda733',
        'str_reserve',
        (8,),
    ),
    (
        'Tide/tests/previous/37-prism.aid',
        '6d237da38d1d41054103235de6afd7d32314eeac46125b35916d846694367ba7',
        'prepare',
        (8,),
    ),
)


def sources(root):
    for path, digest, proc, widths in CASES:
        text = (root / path).read_bytes()
        require(sha256(text).hexdigest() == digest, f'changed local input {path}')
        for width in widths:
            for frontend in ('Python', 'Rust'):
                yield text, dict(source=path, procedure=proc, group=width, frontend=frontend)


def check_coverage(raw, width, status):
    """These fixtures have a single contiguous sequence of postconditions."""
    header, *checks = raw.split(b'(push 1)\n')
    definitions = re.findall(rb'^\(define-fun claim(\d+) \(\) Bool ', header, re.M)
    declared = list(map(int, definitions))
    require(declared and declared == list(range(len(declared))), 'missing claim definition')
    position = 0
    for query in checks:
        terms = list(map(int, re.findall(rb'\bclaim(\d+)\b', query.splitlines()[0])))
        require(terms and terms == declared[position : position + width], 'missing or reordered claim')
        position += len(terms)
    require(status == 'E74' or position == len(declared), 'partial proof reported as complete')


def queries(folder, text, case):
    tool = (
        [sys.executable, '-s', '-B', 'aidc.py']
        if case['frontend'] == 'Python'
        else ['target/release/aidc-rs']
    )
    with TemporaryDirectory(prefix='aid-proof-dump-') as name:
        dump = Path(name) / 'unknown.smt2'
        result = subprocess.run(
            [
                *tool,
                'prove',
                '-',
                '--proc',
                case['procedure'],
                '--format',
                'smt2',
                '--group-claims',
                str(case['group']),
                '--diagnostic-format=json',
                '--dump-unknown',
                dump,
            ],
            cwd=folder,
            env=dict(os.environ, PYTHONPATH='', PYTHONHASHSEED='0'),
            input=text,
            capture_output=True,
            timeout=420,
        )
        if result.returncode == 0:
            require(not result.stderr and not dump.exists(), 'unexpected output on success')
            raw, status = result.stdout, 'proved'
        else:
            require(result.returncode == 1 and not result.stdout, 'unexpected failure')
            error = json.loads(result.stderr)
            require(
                error['code'] == 'E74'
                and error['proof']['procedure'] == case['procedure']
                and error['proof']['status'] == 'unknown'
                and 'counterexample' not in error,
                f'unexpected diagnostic {error.get("code")}',
            )
            heading, _, raw = dump.read_bytes().split(b'\n', 2)
            require(
                heading == b'; AID UNKNOWN diagnostic only. This file authorizes no build.',
                'missing UNKNOWN marker',
            )
            status = 'E74'
    require(raw.startswith(b'(set-logic QF_BV)\n(set-option :timeout 5000)\n'), 'wrong solver budget')
    commands = [line for line in raw.splitlines() if line.startswith(b'(check-sat')]
    check_coverage(raw, case['group'], status)
    require(
        len(set(commands)) == 1 and raw.count(b'(push 1)') == raw.count(b'(pop 1)') == len(commands),
        'expected a fixed plan without entry checks',
    )
    info = dict(
        status=status,
        bytes=len(raw),
        sha256=sha256(raw).hexdigest(),
        queries=len(commands),
        command=commands[0].decode('ascii'),
    )
    return raw, info


def without_commands(script):
    return [line for line in script.splitlines() if not line.startswith(b'(check-sat')]


def measure(script, info):
    start = perf_counter_ns()
    result = subprocess.run(
        ['z3', '-in', '-smt2'],
        input=script,
        capture_output=True,
        check=True,
        timeout=10 * info['queries'] + 5,
    )
    elapsed = (perf_counter_ns() - start) / 1e6
    replies = result.stdout.split()
    require(
        not result.stderr and len(replies) == info['queries'] and set(replies) <= {b'unsat', b'unknown'},
        'invalid reply to exported checks',
    )
    if b'unknown' in replies:
        info['status'] = 'replay_unknown'
        info['failed_query'] = replies.index(b'unknown') + 1
        return None
    return elapsed


def compare(case, versions, samples):
    if 'control' in versions:
        old, prior = versions['control']
        new, current = versions['candidate']
        a, b = without_commands(old), without_commands(new)
        if prior['status'] == current['status'] == 'proved':
            require(a == b and prior['queries'] == current['queries'], 'changed obligations')
        else:
            # UNKNOWN preserves only the attempted prefix. Do not invent
            # the unattempted checks or run the failed program again.
            common = min(len(a), len(b))
            require(a[:common] == b[:common], 'changed proof prefix')
            require(prior['status'] != 'proved' or len(a) >= len(b), 'incomplete control scenario')
            require(current['status'] != 'proved' or len(b) >= len(a), 'incomplete candidate scenario')
        require(prior['command'] != current['command'], 'expected different solver commands')
    rows = {label: [] for label in versions}
    for i in range(samples + 2):
        for label in list(versions) if i % 2 == 0 else reversed(versions):
            script, info = versions[label]
            if info['status'] != 'proved':
                continue
            ms = measure(script, info)
            if i >= 2 and ms is not None:
                rows[label].append(ms)
    report = case.copy()
    for label, (_, info) in versions.items():
        series = rows[label]
        if info['status'] == 'proved':
            require(len(series) == samples, 'missing timing')
            info.update(
                median_ms=round(median(series), 3),
                p95_ms=round(sorted(series)[ceil(0.95 * samples) - 1], 3),
            )
        info['samples_ms'] = [round(t, 3) for t in series]
        report[label] = info
    if 'control' in versions and all(info['status'] == 'proved' for _, info in versions.values()):
        report['paired_ratio'] = round(
            median(a / b for a, b in zip(rows['control'], rows['candidate'], strict=True)), 4
        )
    print(json.dumps(report, sort_keys=True), flush=True)
    return [info['status'] for _, info in versions.values()]


def main(args):
    require(1 <= args.samples <= 100, 'expected 1..100 timings')
    inputs = list(sources(args.folder))
    require((ROOT / 'target/release/aidc-rs').is_file(), 'build the Rust release CLI first')
    with TemporaryDirectory(prefix='aid-compiler-control-') as name:
        inputs_by_version = {}
        if args.compare:
            extract(name, BEFORE_PLANS)
            release(name)
            inputs_by_version['control'] = Path(name)
        inputs_by_version['candidate'] = ROOT
        statuses = []
        for text, case in inputs:
            scripts = {side: queries(folder, text, case) for side, folder in inputs_by_version.items()}
            statuses.extend(compare(case, scripts, args.samples))
    return 3 if any(status != 'proved' for status in statuses) else 0


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--compare', action='store_true', help=f'also build local {BEFORE_PLANS[:7]}')
    parser.add_argument('--samples', type=int, default=5)
    sys.exit(main(parser.parse_args()))
