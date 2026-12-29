"""Verify the checked ratio library, prove the recurrence and compare linked programs."""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random
import shutil
import tempfile

from abi import interface
from aidllvm import TARGETS, emit_bundle
from audit import closed
from check import compile_with_proofs
from model import run
from objectinfo import require
import solver_bridge
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.lumen import stats
from verification.lumen.execution import run as invoke
from verification.native import native_target
from verification.proof import z3_api
from verification.system_contracts import replay
from verification.vector.checks import CFLAGS, FREESTANDING
from verification.vector.equivalence import run as solve

from . import proof, shape

HERE = Path(__file__).parent
LIB = ROOT / 'library/ratio.aid'
LIMIT = 2**64 - 1
SENTINEL = 0x5A5AA5A5FF00CC33


def program():
    return LIB.read_text('ascii') + '\n' + (HERE / 'ticks.aid').read_text('ascii')


def expected(a, b, d):
    if not d:
        return 1, SENTINEL
    value = a * b // d
    return (2, SENTINEL) if value > LIMIT else (0, value)


def vectors():
    edge = (
        0,
        1,
        2,
        3,
        7,
        10**9 - 1,
        10**9,
        10**9 + 1,
        2**32 - 1,
        2**32,
        2**32 + 1,
        2**63 - 1,
        2**63,
        2**63 + 1,
        LIMIT - 1,
        LIMIT,
    )
    yield from product(edge, repeat=3)
    rng = Random(0x001CC712)
    for _ in range(1024):
        a, b, d = [rng.getrandbits(64) for _ in range(3)]
        top = (a * b) >> 64
        for n in (d, top, top + 1, max(0, top - 1)):
            yield a, b, n
    for scale in (1, 19_200_000, 24_000_000, 62_500_000, 10**9 - 1, 10**9, 10**9 + 1, LIMIT):
        last = min(LIMIT, ((LIMIT + 1) * scale - 1) // 10**9)
        for t in (0, 1, last - 1, last, min(LIMIT, last + 1), LIMIT):
            yield t, 10**9, scale


def data(rows):
    lines = [f'#define SENTINEL {SENTINEL}ULL', 'static const uint64_t vectors[][7] = {']
    counts = Counter()
    for a, b, d in rows:
        s, q = expected(a, b, d)
        nt, t = expected(a, 10**9, d)
        counts[s] += 1
        lines.append('{' + ','.join(f'{v}ULL' for v in (a, b, d, s, q, nt, t)) + '},')
    require(set(counts) == {0, 1, 2}, 'missing result code')
    print(f'PASS {len(rows)} inputs, status distribution {dict(sorted(counts.items()))}', flush=True)
    return ('\n'.join([*lines, '};', ''])).encode('ascii')


def theorem(lib, rounds):
    positive = list(proof.cases())
    negative = list(proof.negatives())
    require(len(positive) == 72 and len(negative) == 4, 'missing local proof')
    for key, query in negative:
        solve(lib, query, 'sat')
    timings = []
    entries = {
        key: dict(bytes=len(query), sha256=sha256(query.encode()).hexdigest()) for key, query in positive
    }
    for _ in range(rounds):
        timings.append(sum(solve(lib, query) for key, query in positive))
    sizes = sum(n['bytes'] for n in entries.values())
    print(
        f'PASS 72 UNSAT identities, {sizes} bytes, 4 SAT controls, replay_ns={stats(timings)}', flush=True
    )
    return dict(obligations=entries, bytes=sizes, times_ns=timings, **stats(timings))


def interpreter(module):
    count = 0
    for i, (a, b, d) in enumerate(vectors()):
        if i % 71:
            continue
        for name, args, answer in [
            ('ratio::muldiv', [[SENTINEL], a, b, d], expected(a, b, d)),
            ('nanoseconds', [[SENTINEL], a, d], expected(a, 10**9, d)),
        ]:
            out = run(module, name, args)
            require((out['result'], out['objects']['out'][0]) == answer, 'interpreter mismatch')
            stores = [e for e in out['events'] if e[0] == 'store']
            require(stores == ([] if answer[0] else [['store', 'out', 0]]), 'wrong write footprint')
            count += 1
    print(f'PASS {count} source calls including write counts on failures', flush=True)


def driver(work, target, module):
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'need clang')
    common = [*CFLAGS, *FREESTANDING, '-I.', '-c']
    if target == 'wasm32':
        invoke(work, cc, '--target=wasm32', *common, HERE / 'driver.c', '-o', 'driver.o')
        return
    (work / 'module.h').write_text(interface(module, 'c'))
    if target == native_target():
        invoke(work, 'cc', *CFLAGS, '-I.', '-c', HERE / 'driver.c', '-o', 'host.o')
    flags = [cc, f'--target={target}-linux-gnu', *FLAGS[target], *common, '-fno-pie']
    invoke(work, *flags, HERE / 'driver.c', '-o', 'driver.o')
    invoke(work, *flags, ROOT / 'verification/cross.c', '-o', 'entry.o')


def execute(work, target, blob, opt):
    (work / 'module.o').write_bytes(blob)
    if target == 'wasm32':
        invoke(
            work, 'wasm-ld', '--no-entry', '--export=test_cases', 'driver.o', 'module.o', '-o', 'out.wasm'
        )
        js = "const b=require('fs').readFileSync('out.wasm'),m=new WebAssembly.Module(b);if(WebAssembly.Module.imports(m).length)process.exit(15);process.exit(new WebAssembly.Instance(m,{}).exports.test_cases())"
        invoke(work, 'node', '-e', js)
        return
    closed(blob, target=target, opt=opt)
    if target == native_target():
        invoke(work, 'cc', '-no-pie', 'host.o', 'module.o', '-o', 'host')
        invoke(work, work / 'host')
    invoke(work, 'ld.lld', '-static', '-e', '_start', 'entry.o', 'driver.o', 'module.o', '-o', 'guest')
    closed((work / 'guest').read_bytes())
    invoke(work, 'qemu-' + target, work / 'guest')


def verify(work, rounds):
    text = program()
    lib = z3_api()
    rows = list(vectors())
    payload = data(rows)
    (work / 'vectors.h').write_bytes(payload)
    report = dict(
        host=native_target(),
        z3=solver_bridge.version(),
        inputs=len(rows),
        vectors_sha256=sha256(payload).hexdigest(),
        source_sha256=sha256(text.encode()).hexdigest(),
        objects=[],
    )
    for target in TARGETS:
        mod, proofs = compile_with_proofs(text, target, loops='keep')
        shape.verify(mod)
        if 'proof' not in report:
            for p in proofs:
                replay(lib, p.query, p.conditions, bool(p.entry_requirements))
            interpreter(mod)
            report['proof'] = theorem(lib, rounds)
        driver(work, target, mod)
        for policy in ('expand', 'keep', 'auto', '4'):
            ir = checked_ir(text, mod, True, loops=policy)
            require(
                'i128' not in ir and 'udiv' not in ir and 'sdiv' not in ir, 'wide or dividing instruction'
            )
            for level in range(4):
                files = emit_bundle(ir, target, level)
                blob = files['obj']
                execute(work, target, blob, level)
                report['objects'].append(
                    dict(
                        target=target,
                        level=level,
                        loops=policy,
                        bytes=len(blob),
                        sha256=sha256(blob).hexdigest(),
                    )
                )
            print(
                f'PASS {target} {policy} O0-O3, both raw IRs identical, no runtime dependency', flush=True
            )
    print(f'PASS 64 builds, 16 host, 48 QEMU, 16 Node, {len(rows) * 2 * 80} target calls', flush=True)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--rounds', type=int, default=10)
    args = parser.parse_args()
    require(
        args.rounds > 0 and (not args.json or not (args.json.exists() or args.json.is_symlink())),
        'choose positive rounds and a new path',
    )
    with tempfile.TemporaryDirectory() as work:
        result = verify(Path(work), args.rounds)
    if args.json:
        with args.json.open('x') as out:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write('\n')


if __name__ == '__main__':
    main()
