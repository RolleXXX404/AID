"""Opt-in proof analyses over an already verified source. No build artifacts."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys

from aidllvm import TARGETS
from mutation_model import Inconclusive
from mutation_sites import digest
from semantic_verify import RUST, checked
import solver_bridge
from syntax import normalize_source


def prepare(source, proc, target, rust):
    if rust and not RUST.is_file():
        raise ValueError('build target/release/aidc-rs first')
    module, err, frontends = checked(source, target, rust)
    if err is not None:
        if err.code in ('E74', 'E90'):
            raise Inconclusive(f'original procedure not proved: {err}')
        raise err
    names = [key for key in module.exports if module.visible(key)]
    if not proc:
        if len(names) != 1:
            raise ValueError('select one exported procedure with --proc')
        name = names[0]
    else:
        name = module.resolve(proc)
        if name not in names:
            raise ValueError('expected an exported procedure')
    return module, name, frontends


def outcomes(source, *, proc=None, target='aarch64', rust=False, codes=(), signals=(), budget_ms=120000):
    from outcomes import analyze

    source = normalize_source(source)
    module, name, frontends = prepare(source, proc, target, rust)
    result = analyze(source, module, name, codes=codes, signals=signals, rust=rust, budget_ms=budget_ms)
    result['frontends'] = frontends
    return result


def code(text):
    return int(text, 16 if text.lower().startswith('0x') else 10)


def summary(report):
    print(report['procedure'], report['status'])
    for item in [*report['results'], report['other']]:
        label = str(item.get('code', 'other'))
        if item.get('label'):
            label += f' ({item["label"]})'
        bounds = []
        for signal, r in item.get('signals', {}).items():
            bounds.append(
                f'{signal} min={r["min"]["reads"]} max={r["max"]["reads"]}'
                if r['status'] == 'complete'
                else f'{signal}=UNKNOWN'
            )
        print(label, item['status'], *bounds)
    if report.get('reason'):
        print(report['reason'])


def main(argv):
    action = argv[0]
    parser = argparse.ArgumentParser(prog=f'aidc.py {action}', description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--proc')
    parser.add_argument('--target', choices=TARGETS, default='aarch64')
    parser.add_argument('--module', type=Path, action='append', default=[])
    parser.add_argument(
        '--rust', action='store_true', help='also verify with the independent Rust frontend'
    )
    parser.add_argument('-o', '--out', type=Path, help='write the JSON report to a new file')
    parser.add_argument('--summary', action='store_true', help='show a short summary alongside -o FILE')
    parser.add_argument(
        '--code', type=code, action='append', default=[], help='select a numeric return value, repeatable'
    )
    parser.add_argument(
        '--signal', action='append', default=[], help='select signal(s) for read bounds, default all'
    )
    parser.add_argument(
        '--budget-ms', type=int, default=120000, help='budget to start new probes after source verification'
    )
    args = parser.parse_args(argv[1:])
    if args.summary and not args.out:
        parser.error('--summary requires -o FILE for the complete report')
    try:
        if args.out and (args.out.exists() or args.out.is_symlink()):
            raise ValueError('choose a new report file')
        paths = [*args.module, args.source]
        parts = [p.read_text(encoding='utf-8') for p in paths]
        source = '\n'.join(parts)
        report = outcomes(
            source,
            proc=args.proc,
            target=args.target,
            rust=args.rust,
            codes=args.code,
            signals=args.signal,
            budget_ms=args.budget_ms,
        )
        report['files'] = [
            dict(name=path.name, sha256=digest(text)) for path, text in zip(paths, parts, strict=True)
        ]
        data = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
        if args.out:
            with args.out.open('x', encoding='utf-8') as stream:
                stream.write(data)
            if args.summary:
                summary(report)
        else:
            sys.stdout.write(data)
        return 2 if report['status'] == 'UNKNOWN' else 0
    except (
        ValueError,
        RuntimeError,
        OSError,
        KeyError,
        IndexError,
        TypeError,
        subprocess.TimeoutExpired,
        solver_bridge.SolverError,
    ) as ex:
        inconclusive = isinstance(ex, (Inconclusive, solver_bridge.SolverError, subprocess.TimeoutExpired))
        prefix = 'UNKNOWN: ' if inconclusive else ''
        print(f'{args.source}: {prefix}{ex}', file=sys.stderr)
        return 2 if inconclusive else 1
