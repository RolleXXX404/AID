"""Reproduce the two-law controls, solver costs and reference erasure experiment."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from math import ceil
from time import perf_counter_ns

from aidllvm import TARGETS
from objectinfo import require
import solver_bridge
from verification.proof import z3_api

from .agreement import Rejected
from .comparison import compare
from .compiler import build
from .execute import execute

HERE = Path(__file__).parent


def timing(lib, proof, rounds):
    samples = []
    script = proof.script.encode('ascii')
    for i in range(-2, rounds):
        start = perf_counter_ns()
        cfg = lib.Z3_mk_config()
        ctx = lib.Z3_mk_context(cfg)
        lib.Z3_del_config(cfg)
        try:
            actual = lib.Z3_eval_smtlib2_string(ctx, script).split()
        finally:
            lib.Z3_del_context(ctx)
        elapsed = perf_counter_ns() - start
        require(actual == [b'unsat'] * len(proof.clauses), 'replay status changed')
        if i >= 0:
            samples.append(elapsed)
    return dict(
        **proof.summary(),
        samples_ns=samples,
        median_ns=median(samples),
        p95_ns=sorted(samples)[ceil(len(samples) * 0.95) - 1],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=20)
    args = parser.parse_args()
    require(
        args.rounds >= 1 and not args.json.exists() and not args.json.is_symlink(),
        'choose positive rounds and a new path',
    )
    ref = (HERE / 'cases/transform.aid').read_text()
    candidate = (HERE / 'references/column.aid').read_text()
    wrong = (HERE / 'references/wrong.aid').read_text()
    sample = json.loads((HERE / 'cases/transform.json').read_text())
    result = compare(candidate, ref)
    metadata = dict(z3=solver_bridge.version(), warmup=2, comparison=result.summary(candidate))
    lib = z3_api()
    for lang in ('python', 'rust'):
        timings = metadata[lang] = timing(lib, getattr(result, lang), args.rounds)
        print(
            f'PASS {lang} {timings["claims"]} claims, bytes={timings["bytes"]} median_ns={timings["median_ns"]} p95_ns={timings["p95_ns"]}',
            flush=True,
        )
    try:
        compare(wrong, ref)
    except Rejected as ex:
        require(ex.code == 'M15', 'missing arithmetic counterexample')
        metadata['counterexamples'] = ex.detail['witnesses']
    else:
        raise ValueError('accepted wrong formula')
    checked, _ = build(wrong, opt=0)
    require(execute(checked, sample)['outputs']['y'] == [1, 1, 1], 'negative control not sensitive')
    print(
        'PASS valid but wrong law: two source-level replays, M15, original sample gives [1,1,1]', flush=True
    )
    metadata['objects'] = {}
    for target in TARGETS:
        hashes = []
        for level in range(4):
            options = dict(target=target, opt=level, strict=True)
            plain, a = build(candidate, **options)
            compared, b = build(candidate, against=ref, **options)
            require(compared.reference is not None and plain.reference is None, 'reference omitted')
            for key in ('module.o', 'module.s', 'raw.ll', 'target.ll'):
                require(a[key] == b[key], f'changed code: {key}')
            require(compared.selected.opt == level and not compared.rejected, 'unexpected fallback')
            require(execute(compared, sample)['outputs']['y'] == [20, 30, 10], 'transform sample')
            hashes.append(sha256(a['module.o']).hexdigest())
        metadata['objects'][target] = hashes
        print(
            f'PASS {target} strict O0-O3: 4 identical raw IR, target IR, assembly and object pairs',
            flush=True,
        )
    with args.json.open('x') as out:
        json.dump(metadata, out, sort_keys=True, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
