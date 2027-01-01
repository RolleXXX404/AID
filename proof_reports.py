"""Opt-in proof analyses over an already verified source. No build artifacts."""

from __future__ import annotations

import argparse
import json
import os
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


def independent(
    source,
    *,
    secret,
    local=(),
    proc=None,
    target='aarch64',
    rust=False,
    timeout=5000,
    export=None,
    public_words=(),
    assume=(),
    strategy='default',
    matrix=False,
):
    from independence import analyze

    source = normalize_source(source)
    if matrix:
        from verification.research.matrix.compiler import compile_matrix
        from verification.research.matrix.agreement import Rejected

        try:
            program = compile_matrix(source, target=target, schedule='tile', strict=True)
        except Rejected as ex:
            if ex.code == 'M13':
                raise Inconclusive(str(ex)) from ex
            raise
        name = program.spec.law.name
        if proc and proc != name:
            raise ValueError('the matrix name differs from --proc')
        module = program.selected.module
        frontends = {
            key: dict(status='accepted', ir_sha256=digest(program.selected.raw))
            for key in ('python', 'rust')
        }
    else:
        module, name, frontends = prepare(source, proc, target, rust)
    result = analyze(
        source,
        module,
        name,
        secret=secret,
        local=local,
        timeout=timeout,
        export=export,
        public_words=public_words,
        assume=assume,
        strategy=strategy,
    )
    if matrix:
        result['matrix'] = dict(
            schedule=program.selected.schedule,
            law_sha256=digest(program.spec.canonical()),
            lowered_sha256=digest(program.selected.source),
        )
    result['frontends'] = frontends
    return result


def save(path, data):
    with open(path, 'x', encoding='utf-8', opener=lambda p, flags: os.open(p, flags, 0o600)) as stream:
        stream.write(data)


def code(text):
    if text in ('true', 'false'):
        return text == 'true'
    return int(text, 16 if text.lstrip('-').lower().startswith('0x') else 10)


def summary(report):
    print(report['procedure'], report['status'])
    if report['format'] == 'aid.independence':
        for attempt in report.get('runs', []):
            print(attempt['relation']['mode'], attempt['status'])
        if 'witness' in report:
            print('Different observations:', ', '.join(report['witness']['differences']))
        if report.get('reason'):
            print(report['reason'])
        return
    for item in [*report['results'], report['other']]:
        label = str(item.get('code', 'other')).lower()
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
    if action == 'outcomes':
        parser.add_argument(
            '--code',
            type=code,
            action='append',
            default=[],
            help='select a numeric return value or true/false, repeatable',
        )
        parser.add_argument(
            '--signal', action='append', default=[], help='select signal(s) for read bounds, default all'
        )
        parser.add_argument(
            '--budget-ms',
            type=int,
            default=120000,
            help='budget to start new probes after source verification',
        )
    else:
        parser.add_argument(
            '--matrix', action='store_true', help='check a matrix through its verified tile lowering'
        )
        parser.add_argument(
            '--strategy',
            choices=('default', 'simplify', 'compare'),
            default='default',
            help='select the relation tactic before solving, or compare both independently',
        )
        parser.add_argument(
            '--assume', action='append', default=[], help='restrict an input in both runs, e.g. x[3,7]<=255'
        )
        parser.add_argument(
            '--public',
            action='append',
            default=[],
            help='observe only these cells of one writable view, e.g. dst[3,7]',
        )
        parser.add_argument(
            '--secret',
            action='append',
            required=True,
            help='vary this scalar or view independently, repeatable',
        )
        parser.add_argument(
            '--local',
            action='append',
            default=[],
            help='hide only the contents of this writable view, repeatable',
        )
        parser.add_argument(
            '--timeout-ms', type=int, default=5000, help='relational solver timeout, 1..5000'
        )
        parser.add_argument('--smt2', type=Path, help='also save the QF_BV relation in a new file')
    args = parser.parse_args(argv[1:])
    if args.summary and not args.out:
        parser.error('--summary requires -o FILE for the complete report')
    try:
        if args.out and (args.out.exists() or args.out.is_symlink()):
            raise ValueError('choose a new report file')
        paths = [*args.module, args.source]
        parts = [p.read_text(encoding='utf-8') for p in paths]
        source = '\n'.join(parts)
        common = dict(proc=args.proc, target=args.target, rust=args.rust)
        if action == 'outcomes':
            report = outcomes(
                source, **common, codes=args.code, signals=args.signal, budget_ms=args.budget_ms
            )
        else:
            if args.matrix and args.module:
                raise ValueError('the matrix profile accepts one matrix source')
            if args.smt2 and args.out and args.smt2.resolve() == args.out.resolve():
                raise ValueError('choose separate files for the query and report')
            export = (lambda text: save(args.smt2, text)) if args.smt2 else None
            report = independent(
                source,
                **common,
                secret=args.secret,
                local=args.local,
                public_words=args.public,
                assume=args.assume,
                strategy=args.strategy,
                matrix=args.matrix,
                timeout=args.timeout_ms,
                export=export,
            )
        report['files'] = [
            dict(name=path.name, sha256=digest(text)) for path, text in zip(paths, parts, strict=True)
        ]
        data = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
        if args.out:
            save(args.out, data)
            if args.summary:
                summary(report)
        else:
            sys.stdout.write(data)
        return {'UNKNOWN': 2, 'different': 1, 'conflict': 3}.get(report['status'], 0)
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
