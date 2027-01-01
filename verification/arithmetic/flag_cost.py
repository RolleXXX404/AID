"""Paired timings of one change to the Python CFG verifier, on local sources."""

import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

BASE = '49e9cc91db5d7fb16dfa7c892c42cc6d966a1983'
BEFORE_JOINS = '9812a1789dd4b5402c19706bc784cb6db2072c12'
ROOT = Path(__file__).resolve().parents[2]


def programs(examples_only, *, joins=False):
    for length in () if examples_only else (32, 128, 512):
        chain = ''.join(f'let b{i}=b{i - 1} && b{i - 1};' for i in range(1, length + 1))
        yield (
            f'alias-{length}',
            (
                'proc f(x:u32,a:view<u32,4>)->u32 uses[read(a)]{let b0=x<4;'
                + chain
                + f'guard b{length} else return 7;return a[x];}}'
            ),
        )
    for name in ('flags', 'short_circuit'):
        text = (ROOT / 'examples/systems' / f'{name}.aid').read_text(encoding='ascii')
        yield name, text
        plain, count = re.subn(r'\s+ensures \[[^]]+\]', '', text)
        if not count or 'ensures' in plain:
            raise ValueError('expected non-nested contracts in the two control examples')
        yield name + '-plain', plain
    if joins and not examples_only:
        head = 'proc f(x:u32,b:bool,t:loan view<u32,4>)->bool uses[read(t)]{let safe=x<4;let c=x!=7;'
        for size in (32, 128):
            for label, change in (
                ('branches', 'if b{ok=!ok;}'),
                ('arms', 'ok=when(b){true->safe;else->c;};'),
            ):
                yield f'{label}-{size}', head + 'let mut ok=safe;' + size * change + 'return ok;}'


def worker():
    # Timing excludes I/O and hashing, but includes normal parsing, checking
    # and solver work. The old directory selects a verifier or a full checkout.
    import gc
    import flowcheck
    from check import compile_source

    print(sha256(Path(flowcheck.__file__).read_bytes()).hexdigest(), flush=True)
    for row in sys.stdin:
        src = json.loads(row)
        gc.collect()
        start = perf_counter_ns()
        module = compile_source(src)
        end = perf_counter_ns()
        raw = module.ir.encode()
        print(json.dumps([end - start, sha256(raw).hexdigest()]), flush=True)


def process(stack, directory):
    task = stack.enter_context(
        subprocess.Popen(
            [
                sys.executable,
                '-I',
                '-B',
                '-u',
                '-c',
                'import sys;sys.path[:0]=sys.argv[1:];from verification.arithmetic.flag_cost import worker;worker()',
                str(directory),
                str(ROOT),
            ],
            cwd=ROOT,
            text=True,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
    )
    actual = task.stdout.readline().strip()
    if actual != sha256((directory / 'flowcheck.py').read_bytes()).hexdigest():
        raise ValueError('worker loaded the wrong verifier')
    return task


def measure(before, after, source, n, *, expected=None):
    """Require common IR or one preverified digest per implementation."""
    payload = json.dumps(source) + '\n'
    values = [[], []]
    digest = None
    for i in range(n + 2):
        for side in (0, 1) if i % 2 == 0 else (1, 0):
            task = (before, after)[side]
            task.stdin.write(payload)
            task.stdin.flush()
            ns, raw = json.loads(task.stdout.readline())
            if expected is not None:
                if raw != expected[side]:
                    raise ValueError('worker did not produce the independently checked IR')
            elif digest is not None and digest != raw:
                raise ValueError('verification changed the emitted module')
            digest = raw
            if i >= 2:
                values[side].append(ns / 1e6)
    return dict(
        raw_sha256=expected if expected is not None else digest,
        median_ms=[round(median(v), 3) for v in values],
        p95_ms=[round(sorted(v)[ceil(0.95 * n) - 1], 3) for v in values],
        median_ratio=round(median(a / b for a, b in zip(*values, strict=True)), 3),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=20)
    parser.add_argument('--examples-only', action='store_true', help='omit synthetic alias chains')
    parser.add_argument(
        '--joins', action='store_true', help='compare the full frontend before shared flag joins'
    )
    opt = parser.parse_args()
    if opt.pairs < 1:
        parser.error('expected a positive number of pairs')
    with TemporaryDirectory() as work, ExitStack() as stack:
        old = Path(work)
        if opt.joins:
            control = 'full frontend from ' + BEFORE_JOINS
            data = subprocess.check_output(
                ['git', '--no-replace-objects', 'archive', BEFORE_JOINS], cwd=ROOT, timeout=120
            )
            subprocess.run(['tar', '-xf', '-'], cwd=old, input=data, timeout=120, check=True)
        else:
            control = 'flowcheck.py from ' + BASE
            (old / 'flowcheck.py').write_bytes(
                subprocess.check_output(
                    ['git', '--no-replace-objects', 'show', BASE + ':flowcheck.py'], cwd=ROOT, timeout=60
                )
            )
        before = process(stack, old)
        after = process(stack, ROOT)
        print(
            f'Python {sys.version.split()[0]}, control {control}, {opt.pairs} pairs after two warmup pairs'
        )
        print('Columns: control, candidate. Ratio: control/candidate within each pair.')
        previous = None
        for name, src in programs(opt.examples_only, joins=opt.joins):
            info = measure(before, after, src, opt.pairs)
            if name.endswith('-plain') and info['raw_sha256'] != previous:
                raise ValueError('removing the control contracts changed the code')
            previous = info['raw_sha256']
            print(name, json.dumps(info), flush=True)
        for task in (before, after):
            task.stdin.close()
            if task.wait(timeout=30):
                raise ValueError('measurement worker failed')


if __name__ == '__main__':
    main()
