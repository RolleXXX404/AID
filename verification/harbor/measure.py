"""Time the state traversal separately from AID compilation or JSON serialization."""

import argparse
import gc
import math
from pathlib import Path
from statistics import median
import tracemalloc
from time import perf_counter_ns

from finite_abi import load_spec
from library.finite import explore
from library.finite_graph import collect
from objectinfo import require
from tool_reports import parse, verify_source
from verification.harbor import read_case


def measure(source, samples):
    files = read_case(source)
    raw = files['src/port.aid']
    bound = load_spec(verify_source(raw, True), files['src/port.json'])
    policy = bound.policy('pilot', 'done')
    expected = parse(files['reports/cross.json'])['pilot_steps']
    model, limits = bound.model, bound.limits
    modes = ('plain', 'states', 'policy', 'graph', 'both')
    timings = {name: [] for name in modes}

    def execute(name):
        start = perf_counter_ns()
        index = None
        if name == 'plain':
            r = explore(model, limits)
        else:
            r, index = collect(
                model,
                limits,
                edges=name in ('graph', 'both'),
                policy=policy if name in ('policy', 'both') else None,
            )
        ms = (perf_counter_ns() - start) / 1e6
        require(
            (r.status, r.depth, r.states, r.transitions, r.attempts, r.queue_peak)
            == ('closed', 23, 319, 1028, 3828, 33),
            'different search result',
        )
        if index:
            require(len(index.visits) == 319, 'missing visits')
            require((index.outgoing is not None) == (name in ('graph', 'both')), 'unexpected adjacency')
            if index.outgoing:
                require(sum(len(x) for x in index.outgoing.values()) == 1028, 'incomplete adjacency')
            if name in ('policy', 'both'):
                require(
                    {str(k): n for k, n in index.recovery.histogram().items()} == expected,
                    'wrong durations',
                )
        return ms

    for name in modes:
        print('warmup', name, f'{execute(name):.3f} ms', flush=True)
    for i in range(samples):
        # Balance each position and both traversal orders in blocks of ten.
        j = i % len(modes)
        order = modes[j:] + modes[:j]
        for name in order if i // len(modes) % 2 == 0 else reversed(order):
            ms = execute(name)
            timings[name].append(ms)
            print(name, i + 1, f'{ms:.3f} ms', flush=True)
    for name, series in timings.items():
        print(
            'PASS',
            name,
            len(series),
            'samples median',
            f'{median(series):.3f} ms p95',
            f'{sorted(series)[math.ceil(samples * 0.95) - 1]:.3f} ms',
            flush=True,
        )
    # A separate pass prevents the heap profiler from biasing elapsed times.
    for name in modes:
        gc.collect()
        tracemalloc.start()
        try:
            execute(name)
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        print('PASS', name, 'Python traced heap peak', peak, 'bytes', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--samples', type=int, default=20)
    args = parser.parse_args()
    require(args.samples > 0, 'positive sample count required')
    measure(args.source, args.samples)
