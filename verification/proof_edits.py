"""Replay ordered edits through the two independent incremental proof CLIs."""

import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
from math import ceil
import os
from pathlib import Path
import select
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import perf_counter_ns

from objectinfo import require
from verification.frontend import OUT, ROOT
from verification.serpent import application, changed, steering

PYTHON = [sys.executable, '-B', ROOT / 'aid']
RUST = [OUT / 'release' / 'aidc-rs']


@contextmanager
def process(cli, options=(), env=None):
    """The producer waits for every answer. A missing flush must fail here."""
    with TemporaryFile() as err:
        proc = subprocess.Popen(
            [*cli, 'prove', '--incremental', *options, '-'],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=err,
            env=env,
        )
        count = 0
        failed = False

        def submit(source):
            nonlocal count, failed
            raw = source.encode() if isinstance(source, str) else source
            require(b'\0' not in raw, 'a frame may not contain NUL')
            count += 1
            start = perf_counter_ns()
            proc.stdin.write(raw + b'\0')
            proc.stdin.flush()
            require(select.select([proc.stdout], [], [], 240)[0], f'no reply to revision {count}')
            line = proc.stdout.readline()
            elapsed = (perf_counter_ns() - start) / 1e6
            require(line.endswith(b'\n'), f'incomplete output for revision {count}')
            row = json.loads(line)
            require(
                (row['format'], row['version'], row['request']) == ('aid.incremental', 1, count),
                'bad framing',
            )
            failed |= not row['ok']
            if row['ok']:
                entries = row['procedures']
                require(
                    sum(p['reused_queries'] for p in entries) == row['reused_queries'], 'wrong reuse count'
                )
                require(
                    sum(p['queries'] for p in entries) == row['solver_queries'] + row['reused_queries'],
                    'wrong solver count',
                )
                require(
                    all(
                        p['reused'] == (p['reused_queries'] == p['queries'])
                        and p['queries'] > 0
                        and p['smt_bytes'] > 0
                        and p['passes'] > 0
                        for p in entries
                    ),
                    'invalid procedure costs',
                )
            else:
                require('error' in row and 'procedures' not in row, 'partial module')
            return row, elapsed

        try:
            yield submit
            proc.stdin.close()
            require(proc.wait(timeout=60) == int(failed), 'wrong final exit status')
            require(not proc.stdout.read() and err.tell() == 0, 'extra CLI output')
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            proc.stdin.close()
            proc.stdout.close()


def check(cli, label):
    sys.path.insert(0, str(ROOT / 'tests'))
    from test_revisions import BASE, BODY, HELPER, POWER, CALLER, COLD, stream_case

    for width in (1, 8):
        for capacity in (0, 1, 16 << 20):
            with process(cli, ['--group-claims', str(width), '--cache-bytes', str(capacity)]) as submit:
                for source, want in stream_case():
                    row, _ = submit(source)
                    if isinstance(want, str):
                        require(not row['ok'] and row['error']['code'] == want, f'{label} expected {want}')
                    else:
                        counts = want if capacity > 1 else (sum(want), 0)
                        require(
                            row['ok'] and (row['solver_queries'], row['reused_queries']) == counts,
                            f'{label} expected {counts}, got {row}',
                        )
                row, _ = submit(b'\xff')
                require(not row['ok'], 'accepted invalid source encoding')
            print(
                'PASS',
                label,
                'group',
                width,
                'capacity',
                capacity,
                '12 edits and invalid UTF-8',
                flush=True,
            )
    with process(cli, ['--require-sumsq', 'power']) as submit:
        for i, src in enumerate([POWER, POWER, POWER.replace('samples[k]', 'samples[0]'), POWER]):
            row, _ = submit(src)
            if i == 2:
                require(not row['ok'] and row['error']['code'] == 'E73', 'reused the wrong fold')
            else:
                require(
                    row['sumsq'] == ['power'] and (row['solver_queries'] == 0) == (i > 0),
                    'wrong law results',
                )
    with TemporaryDirectory() as work:
        d = Path(work)
        module = d / 'space in this name.aid'
        other = d / 'entry.aid'
        top = 'use lib::bound;\n' + CALLER
        other.write_text(top)
        with process(cli, ['--module', str(module)]) as submit:
            require(not submit(top)[0]['ok'], 'missing module')
            for helper, want in [
                (HELPER, (4, 0)),
                (HELPER, (0, 4)),
                (HELPER.replace('=x;', '=3;'), (2, 2)),
                (HELPER.replace('=x;', '=9;'), 'E72'),
                (HELPER, (0, 4)),
            ]:
                module.write_text('module lib {pub ' + helper + '}')
                row, _ = submit(top)
                if isinstance(want, str):
                    e = row['error']
                    require(
                        e['code'] == want and e['file'] == str(module) and e['line'] == 1,
                        'stale module location',
                    )
                else:
                    require((row['solver_queries'], row['reused_queries']) == want, 'stale imported proof')
            row, _ = submit(top.replace('y<4', 'y<=4'))
            e = row['error']
            require(
                e['code'] == 'E76'
                and e['file'] == '-'
                and e['line'] == 2
                and e['counterexample']['requirement_file'] == str(module),
                'lost cross-file diagnostic',
            )
        sources = [d / 'one.aid', d / 'two.aid']
        for path, body in zip(sources, [BASE, BODY], strict=True):
            path.write_text(body)
        result = subprocess.run(
            [*cli, 'prove', '--incremental', *sources], capture_output=True, timeout=60, check=True
        )
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        require([r['solver_queries'] for r in rows] == [5, 2] and not result.stderr, 'wrong file sequence')
        for flags in [
            ['--cache-bytes', '-1', '-'],
            ['--group-claims', '0', '-'],
            ['-', str(other)],
            ['--bad', '-'],
            ['--cache-bytes', 'text', '-'],
            ['--require-sumsq=', '-'],
            ['--incremental', '-'],
            ['--module', '-', '-'],
        ]:
            p = subprocess.run(
                [*cli, 'prove', '--incremental', *flags], input=b'', capture_output=True, timeout=30
            )
            require(p.returncode == 2 and not p.stdout and p.stderr, 'bad options accepted')
        p = subprocess.run(
            [*cli, 'prove', '--incremental', '-'], input=b'', capture_output=True, timeout=30
        )
        require(p.returncode == 1 and not p.stdout, 'empty stream marked successful')
        if label != 'Python':
            # Exercise the existing in-process library fallback in the absence of the native executable.
            (d / 'python3').symlink_to(sys.executable)
            with process(cli, env=dict(os.environ, PATH=str(d))) as submit:
                for _ in range(2):
                    row, _ = submit(COLD)
                    require(
                        row['ok'] and row['solver_queries'] == 1,
                        'unidentified solver admitted earlier result',
                    )
    print(
        'PASS',
        label,
        'law, module reload, location, ordered files, invalid options and empty stream',
        flush=True,
    )


def unknown(cli, label):
    """A synthetic solver with a stable identity reports two unknowns in a row."""
    sys.path.insert(0, str(ROOT / 'tests'))
    from test_revisions import COLD

    with TemporaryDirectory() as work:
        d = Path(work)
        stub = d / 'z3'
        stub.write_text(f"""#!{sys.executable}
import sys
if sys.argv[1:]==['-version']:
    print('Z3 version test')
else:
    sys.stdin.buffer.read()
    with open({str(d / 'attempts')!r},'ab') as out:out.write(b'x')
    print('unknown')
""")
        stub.chmod(0o700)
        with process(cli, env=dict(os.environ, PATH=str(d))) as submit:
            for _ in range(2):
                row, _ = submit(COLD)
                require(not row['ok'] and row['error']['code'] == 'E74', 'inconclusive proof was promoted')
        require((d / 'attempts').read_bytes() == b'xx', 'wrong number of inconclusive solver requests')
    print('PASS', label, 'two UNKNOWN responses, two E74 refusals, no retry and no cached success')


def app_check(root):
    original, edits = application(root)
    body, law = steering(original)
    print('External Serpent source', sha256(original.encode()).hexdigest(), flush=True)
    for width in (1, 8):
        results = []
        for name, cli in [('Python', PYTHON), ('Rust', RUST)]:
            decisions = []
            with process(cli, ['--group-claims', str(width), '--require-sumsq', 'radius']) as submit:
                for step, text, misses in [
                    ('cold', original, None),
                    ('identical', original, []),
                    ('body', body, ['steer']),
                    ('contract', law, ['steer', 'tick']),
                    ('revert', original, []),
                ]:
                    row, ms = submit(text)
                    require(
                        row['ok'] and row['sumsq'] == ['radius'],
                        f'{name} {step}: {row.get("error", {}).get("code")}',
                    )
                    parts = row['procedures']
                    require(
                        len(parts) == 27 and sum(t['conditions'] for t in parts) == 230,
                        'incomplete application',
                    )
                    active = [p['procedure'] for p in parts if not p['reused']]
                    require(
                        misses == active if misses is not None else len(active) == 27,
                        'unexpected invalidation',
                    )
                    counts = (row['solver_queries'], row['reused_queries'])
                    decisions.append((step, counts, active))
                    print(
                        name,
                        width,
                        step,
                        *counts,
                        'queries new / reused',
                        sum(p['smt_bytes'] for p in parts),
                        'bytes',
                        f'{ms:.3f} ms',
                        flush=True,
                    )
                for key, edit in sorted(edits.items()):
                    row, ms = submit(changed(original, edit))
                    status = 'OK' if row['ok'] else row['error']['code']
                    require(
                        status == edit['status'], f'{key} {name} expected {edit["status"]}, got {status}'
                    )
                    fault = None if row['ok'] else (row['error']['line'], row['error']['column'])
                    decisions.append((key, status, fault))
                    print(name, width, key, status, fault, f'{ms:.3f} ms', flush=True)
                row, _ = submit(original)
                require(row['ok'] and row['solver_queries'] == 0, 'failed revision evicted the original')
            results.append(decisions)
        require(results[0] == results[1], 'divergent decisions on the application')
        print('PASS Serpent group', width, 'both frontends, all nine mutations and recovery', flush=True)


def benchmark(root, samples):
    original, _ = application(root)
    benchmark_source(original, samples, claims=230, queries=116)


def benchmark_source(original, samples, *, claims, queries, contract_queries=None):
    """Measure edit cost with and without a populated session for the same text."""
    header = original.index('fn steer(')
    start = original.index('{', header)
    require(original[start:].count('previous & 3') == 1, 'ambiguous edit for producer')
    if contract_queries is not None:
        require(original[header:start].count('result < 4') == 1, 'ambiguous steering law')
    for name, cli in [('Python', PYTHON), ('Rust', RUST)]:
        options = ['--require-sumsq', 'radius', '--group-claims', '8']
        times = {'cold': [], 'edit': [], 'same': []}
        if contract_queries is not None:
            times['contract'] = []
        sizes = {key: [] for key in times}
        with process(cli, options) as warm, process(cli, [*options, '--cache-bytes', '0']) as cold:
            for submit in (cold, warm):
                first, ms = submit(original)
                require(
                    first['ok']
                    and first['solver_queries'] == queries
                    and sum(p['conditions'] for p in first['procedures']) == claims
                    and first['sumsq'] == ['radius'],
                    'failed warmup',
                )
                print(name, 'warmup', f'{ms:.3f} ms', flush=True)
            for i in range(1, samples + 1):
                # Each fresh expression preserves the two least significant
                # bits, but changes the SMT of this helper on every edit.
                text = original[:start] + original[start:].replace(
                    'previous & 3', f'(previous +% {4 * i}) & 3', 1
                )
                jobs = [('cold', cold, text, queries), ('edit', warm, text, 1), ('same', warm, original, 0)]
                if contract_queries is not None:
                    # The extra conjunct follows from result < 4. Every edit
                    # changes the source law seen by the caller, but leaves
                    # the number of obligations and the behaviour unchanged.
                    law = original[header:start].replace('result < 4', f'result < 4 && result != {4 + i}')
                    updated = original[:header] + law + original[start:]
                    jobs.append(('contract', warm, updated, contract_queries))
                for label, submit, source, new in jobs if i % 2 else reversed(jobs):
                    row, ms = submit(source)
                    require(
                        row['ok']
                        and row['solver_queries'] == new
                        and row['reused_queries'] == queries - new,
                        f'{name} {label} {i} wrong plan or refusal',
                    )
                    require(
                        sum(p['conditions'] for p in row['procedures']) == claims
                        and row['sumsq'] == ['radius'],
                        'missing application law',
                    )
                    if label != 'cold':
                        active = [p['procedure'] for p in row['procedures'] if not p['reused']]
                        require(
                            active == {'same': [], 'edit': ['steer'], 'contract': ['steer', 'tick']}[label],
                            'unexpected dependencies',
                        )
                    size = sum(p['smt_bytes'] for p in row['procedures'])
                    sizes[label].append(size)
                    times[label].append(ms)
                    print(name, label, i, f'{ms:.3f} ms', new, 'queries', size, 'bytes', flush=True)
                require(sizes['cold'][-1] == sizes['edit'][-1], 'different proof plans for the same edit')
        for label, series in times.items():
            ordered = sorted(series)
            print(
                'PASS',
                name,
                label,
                samples,
                'samples',
                min(sizes[label]),
                max(sizes[label]),
                'bytes',
                f'median {median(series):.3f} ms p95 {ordered[ceil(0.95 * samples) - 1]:.3f} ms',
                flush=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--serpent', type=Path)
    parser.add_argument('--samples', type=int)
    args = parser.parse_args()
    if args.samples is not None:
        require(args.serpent and 1 <= args.samples <= 32, 'use --serpent DIR and 1..32 samples')
        benchmark(args.serpent, args.samples)
    elif args.serpent:
        app_check(args.serpent)
    else:
        check(PYTHON, 'Python')
        for mode in ('debug', 'release'):
            cli = [OUT / mode / 'aidc-rs']
            check(cli, mode)
            unknown(cli, mode)


if __name__ == '__main__':
    main()
