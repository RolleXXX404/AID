"""Reproduce the record of hash-dependent verifier failures with local compilers."""

from argparse import ArgumentParser
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from aidllvm import TARGETS
from objectinfo import require
from verification.frontend import OUT, ROOT
from verification.rust_frontend import Corpus

BASE = '663ebbf912f6e7ce5e2d076018ef670d1d36dc79'

# The previous compiler has its own check, syntax and flowcheck modules.
# Only count the two known failures in that process. Let every other exception
# terminate the experiment. No exception is accepted in the candidate.
WORKER = """
from hashlib import sha256
import json, sys
from check import compile_source
from flowcheck import InvalidGraph
from syntax import AidError
out = []
for text in json.load(sys.stdin):
    try:
        module = compile_source(text)
    except AidError as ex:
        out.append([ex.code, [ex.token.line, ex.token.col]])
    except (InvalidGraph, TypeError) as ex:
        if sys.argv[1] != 'control' or str(ex) not in (
            "argument of type 'int' is not iterable", 'f: unproven index'
        ):
            raise
        out.append([type(ex).__name__, str(ex)])
    else:
        out.append(['OK', sha256(module.ir.encode()).hexdigest()])
json.dump(out, sys.stdout)
"""


def decisions(root, seed, inputs, mode):
    # -I would ignore PYTHONHASHSEED. Use the working directory for imports
    # with an empty search path and user site packages disabled.
    return json.loads(
        subprocess.check_output(
            [sys.executable, '-s', '-B', '-c', WORKER, mode],
            cwd=root,
            input=inputs,
            env=dict(os.environ, PYTHONPATH='', PYTHONHASHSEED=str(seed)),
            timeout=120,
        )
    )


def compare(seeds):
    sys.path.insert(0, str(ROOT / 'tests'))
    from test_flag_cells import cases

    probes = list(cases())
    inputs = json.dumps([source for source, _ in probes]).encode()
    totals = Counter()
    reference = None
    with TemporaryDirectory(prefix='aid-flag-cells-') as name:
        archive = subprocess.check_output(
            ['git', '--no-replace-objects', 'archive', BASE],
            cwd=ROOT,
            timeout=120,
            env=dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='file'),
        )
        subprocess.run(['tar', '-xf', '-'], cwd=Path(name), input=archive, timeout=120, check=True)
        for seed in range(seeds):
            old = decisions(name, seed, inputs, 'control')
            new = decisions(ROOT, seed, inputs, 'candidate')
            if reference is None:
                reference = new
            require(new == reference, f'different IR or diagnostic at seed {seed}')
            for previous, current, (_, expected) in zip(old, new, probes, strict=True):
                require(current[0] == expected, f'wrong result {current} at seed {seed}')
                if previous[0] in ('InvalidGraph', 'TypeError'):
                    require(expected == 'OK', 'unexpected rejection after verifier failure')
                else:
                    require(previous == current, 'changed IR or diagnostic for a completed case')
            counts = Counter(item[0] for item in old)
            totals.update(counts)
            print(seed, dict(counts), '->', dict(Counter(item[0] for item in new)), flush=True)
    print(BASE, dict(totals))
    print(f'PASS {seeds * len(probes)} cases, stable IR and diagnostics')
    for target in TARGETS:
        corpus = Corpus()
        for source, expected in probes:
            corpus.add(source, target)
            require(corpus.cases[-1][2].split()[0] == expected, f'wrong decision on {target}')
        print(target, dict(corpus.codes), flush=True)
        corpus.compare_pair(*(OUT / profile / 'examples/check_corpus' for profile in ('debug', 'release')))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--seeds', type=int, default=32)
    args = parser.parse_args()
    require(1 <= args.seeds <= 256, 'expected 1..256 seeds')
    compare(args.seeds)
