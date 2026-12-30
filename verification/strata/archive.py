"""Separate product operand choice from grouping in a verified Strata header."""

from collections import Counter
import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from aidllvm import emit_bundle
from check import compile_source
from model import run
from mutation_model import arguments, confirm_violation
from mutation_sites import Body
from objectinfo import require
from semantic_verify import checked
from verification.frontend import ROOT, checked_ir
from verification.strata import MANIFEST, TARGETS, case, check_files


def shapes(src):
    anchor = 'result > 0 => h[11] <= result,\n        result > 0 => h[10] <= h[4] * h[5]'
    require(src.count(anchor) == 1, 'unexpected str_header specification')
    for split in (True, False):
        for factor in ('h[5]', 'result'):
            item = anchor.replace('h[4] * h[5]', 'h[4] * ' + factor)
            if not split:
                item = item.replace(',\n        result > 0 =>', ' &&')
            label = ('split' if split else 'joined') + '_' + ('input' if factor == 'h[5]' else 'result')
            yield label, src.replace(anchor, item)


def check_lowering(read, variants):
    for target in TARGETS:
        ref = None
        for label, text in variants.items():
            m = compile_source(text, target, loops='auto')
            raw = checked_ir(text, m, True)
            if ref is None:
                ref = raw
                bundle = emit_bundle(raw, target, 3)
                check_files(
                    read,
                    target,
                    'archive',
                    {
                        'raw.ll': raw.encode(),
                        'target.ll': bundle['ir'],
                        'module.s': bundle['asm'],
                        'module.o': bundle['obj'],
                    },
                )
            require(raw == ref, f'changed code for {target} {label}')
        print(f'PASS {target} both frontends on four specifications and reference O3 hashes', flush=True)


def negative(variants):
    line = 'guard h[10] <= tick * n else return 0;'
    for label, text in variants.items():
        require(text.count(line) == 1, 'missing header check')
        original = compile_source(text)
        body = Body(text, original, 'str_header')
        changed = text.replace(line, '')
        _, err, frontends = checked(changed, 'aarch64', True)
        require(err is not None and err.code == 'E72', 'missing negative diagnosis')
        unchecked = compile_source(body.interpreted_source(changed))
        for diagnostic in frontends.values():
            c = diagnostic['counterexample']
            require(
                c['cause'] == 'false' and c['condition'] == (7 if label.startswith('split') else 6),
                'unexpected failing condition',
            )
            args = arguments(original.exports['str_header'], c['inputs'], {})
            words = args[0]
            actual = run(unchecked, 'str_header', args)
            require(
                actual['result'] == words[5] != 0 and words[10] > words[4] * words[5],
                'invalid header witness',
            )
            err.counterexample = c
            confirm_violation(changed, original, 'str_header', err, args)
    print('PASS 8 E72 witnesses, missing product guard, correct condition and executed return', flush=True)


def attempt(root, tool, source, dump, *, baseline, split):
    exe = (
        [sys.executable, '-B', root / 'aidc.py'] if tool == 'python' else [root / 'target/release/aidc-rs']
    )
    args = [
        *exe,
        'prove',
        source,
        '--format',
        'smt2',
        '--proc',
        'str_header',
        '--target',
        'x86_64',
        '--diagnostic-format=json',
        '--dump-unknown',
        dump,
    ]
    start = perf_counter_ns()
    p = subprocess.run(args, cwd=root, capture_output=True, timeout=60)
    duration = perf_counter_ns() - start
    if p.returncode == 0 and not p.stderr and not dump.exists():
        state, data, count = 'proved', p.stdout, 10 if split else 9
    elif baseline and p.returncode == 1 and not p.stdout and dump.is_file():
        diag = json.loads(p.stderr)
        require(diag['code'] == 'E74' and 'str_header' in diag['message'], 'unexpected baseline rejection')
        state = 'E74'
        notice, info, data = dump.read_bytes().split(b'\n', 2)
        require(b'UNKNOWN' in notice and b'str_header' in info, 'missing unknown prefix')
        count = 7 if split else 6
    else:
        raise ValueError(
            f'{tool} {source.name}: unresolved verification, exit {p.returncode}, {p.stderr[:320]!r}'
        )
    require(
        data.count(b'(check-sat') == count
        and b'(set-logic QF_BV)' in data
        and b'(set-option :timeout 5000)' in data,
        'unexpected budget or query count',
    )
    return state, duration, dict(bytes=len(data), queries=count, sha256=sha256(data).hexdigest())


def bench(directory, variants, roots, repetitions):
    rows = {}
    jobs = []
    for label, text in variants.items():
        source = directory / f'{label}.aid'
        source.write_text(text, encoding='utf-8')
        for tool in ('python', 'rust'):
            for tag, root in roots.items():
                jobs.append((tag, root, label, source, tool))
    for i in range(repetitions):
        for tag, root, label, source, tool in jobs[:: (-1 if i % 2 else 1)]:
            dump = directory / f'{label}-{tool}-{tag}-{i}.smt2'
            status, duration, meta = attempt(
                root, tool, source, dump, baseline=tag == 'before', split=label.startswith('split')
            )
            key = (tag, label, tool, status)
            old, times = rows.setdefault(key, (meta, []))
            require(meta == old, 'unstable SMT serialization')
            times.append(duration)
        print(f'trial {i + 1}/{repetitions}', flush=True)
    counts = Counter()
    for (tag, label, tool, status), (meta, times) in sorted(rows.items()):
        counts[f'{tag} {status}'] += len(times)
        print(
            json.dumps(
                dict(
                    profile=tag,
                    case=label,
                    frontend=tool,
                    status=status,
                    **meta,
                    times_ns=times,
                    median_ms=median(times) / 1e6,
                    p95_ms=sorted(times)[ceil(0.95 * len(times)) - 1] / 1e6,
                ),
                sort_keys=True,
            ),
            flush=True,
        )
    print('Outcomes', dict(counts), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument(
        '--baseline', type=Path, help='local trusted AID compiler tree with a built Rust CLI'
    )
    parser.add_argument('--trials', type=int, default=1)
    args = parser.parse_args()
    require(1 <= args.trials <= 100, 'expected 1..100 trials')
    read = case(args.project)
    variants = dict(shapes(read('aid/archive.aid')))
    print('Strata SHA256SUMS', MANIFEST, flush=True)
    check_lowering(read, variants)
    negative(variants)
    roots = {'before': args.baseline.resolve()} if args.baseline else {}
    roots['after'] = ROOT
    with TemporaryDirectory() as work:
        bench(Path(work), variants, roots, args.trials)


if __name__ == '__main__':
    main()
