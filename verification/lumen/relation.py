"""Recheck the public observer on Lumen and run the actual solver inputs on four targets."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import tempfile
from time import perf_counter_ns

from abi import interface
from aidllvm import emit_bundle
from audit import closed
from check import compile_source
from objectinfo import require
from proof_reports import independent
from verification.cross import FLAGS
from verification.frontend import ROOT, checked_ir
from verification.lumen import case, output, stats
from verification.lumen.execution import run
from verification.native import native_target
from verification.proof import z3_api
from verification.vector.checks import CFLAGS, FREESTANDING

HERE = Path(__file__).resolve().parent


def solve(lib, query, answers):
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    lib.Z3_del_config(cfg)
    try:
        replies = lib.Z3_eval_smtlib2_string(ctx, query).strip().split()
        require(replies == answers, 'query did not replay')
    finally:
        lib.Z3_del_context(ctx)


def verify(text, name, status, work, rounds):
    saved = []
    data = independent(text, proc=name, secret=['priv'], local=['local'], rust=True, export=saved.append)
    require(data['status'] == status, f'{name}: {data.get("reason")}')
    query = saved[0].encode('ascii')
    header = data['relation']
    require(header['queries'] == 2 and sha256(query).hexdigest() == header['sha256'], 'query changed')
    expected = [b'sat', b'unsat' if status == 'independent' else b'sat']
    require(run(work, 'z3', '-in', '-smt2', data=query).split() == expected, 'independent CLI replay')
    lib = z3_api()
    samples = []
    for i in range(-2, rounds):
        start = perf_counter_ns()
        solve(lib, query, expected)
        if i >= 0:
            samples.append(perf_counter_ns() - start)
    info = dict(
        **header, source_sha256=data['source_sha256'], status=status, samples_ns=samples, **stats(samples)
    )
    print(
        f'PASS {name} {status} sites={header["event_sites"]} bytes={len(query)} replay_ns={stats(samples)}',
        flush=True,
    )
    return data.get('witness'), info


def driver(work, target, mod):
    cc = shutil.which('clang-19') or shutil.which('clang')
    require(cc, 'need clang')
    code = HERE / 'relation.c'
    common = [*CFLAGS, *FREESTANDING, '-I.', '-c']
    if target == 'wasm32':
        run(work, cc, '--target=wasm32', *common, code, '-o', 'driver.o')
        return
    (work / 'module.h').write_text(interface(mod, 'c'))
    if target == native_target():
        run(work, 'cc', *CFLAGS, '-I.', '-fno-tree-vectorize', '-c', code, '-o', 'host.o')
    flags = [cc, f'--target={target}-linux-gnu', *FLAGS[target], *common, '-fno-pie']
    run(work, *flags, code, '-o', 'driver.o')
    run(work, *flags, ROOT / 'verification/cross.c', '-o', 'entry.o')


def machine(work, source, inputs):
    # The observer also compares transient AID writes. The native oracle
    # covers only final public pixels, commands, local pixels and status.
    rows = []
    for base, priv, mask, local, cast, cmd in inputs:
        words = base + priv + [mask] + local + cast + [cmd['x'], cmd['color']]
        require(
            len(words) == 11 and all(type(v) is int and 0 <= v < 2**32 for v in words),
            'invalid model words',
        )
        rows.append('{' + ','.join(f'{v}u' for v in words) + '}')
    (work / 'witness.h').write_text('static const uint32_t examples[2][11]={' + ','.join(rows) + '};\n')
    for target in (*FLAGS, 'wasm32'):
        mod = compile_source(source, target)
        raw = checked_ir(source, mod, True)
        driver(work, target, mod)
        for level in range(4):
            obj = emit_bundle(raw, target, level)['obj']
            (work / 'pair.o').write_bytes(obj)
            if target == 'wasm32':
                run(
                    work,
                    'wasm-ld',
                    '--no-entry',
                    '--export=test_cases',
                    'driver.o',
                    'pair.o',
                    '-o',
                    'p.wasm',
                )
                js = "const b=require('fs').readFileSync('p.wasm');const i=new WebAssembly.Instance(new WebAssembly.Module(b),{});process.exit(i.exports.test_cases())"
                run(work, 'node', '-e', js)
            else:
                closed(obj, target=target, opt=level)
                if target == native_target():
                    run(work, 'cc', '-no-pie', 'host.o', 'pair.o', '-o', 'host')
                    run(work, work / 'host')
                run(
                    work,
                    'ld.lld',
                    '-static',
                    '-e',
                    '_start',
                    'driver.o',
                    'entry.o',
                    'pair.o',
                    '-o',
                    'pairs',
                )
                closed((work / 'pairs').read_bytes())
                run(work, 'qemu-' + target, work / 'pairs')
        print(f'PASS {target} O0-O3: 2 solver inputs and 4096 additional inputs per program', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--rounds', type=int, default=20)
    args = parser.parse_args()
    require(args.rounds >= 1, 'need positive round count')
    output(args.json, args.lumen)
    supplied = case(args.lumen)('aid/raster.aid')
    pair = (HERE / 'pair.aid').read_text('ascii')
    route = (
        pair[pair.index('proc compose') :]
        .replace('proc compose', 'proc route')
        .replace('cmd.x = cast[1]', 'cmd.x = priv[1]')
    )
    text = pair + '\n' + route
    data = {}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, src, expected in [
            ('fork16', supplied, 'independent'),
            ('compose', text, 'independent'),
            ('route', text, 'different'),
        ]:
            witness, data[name] = verify(src, name, expected, work, args.rounds)
        left, right = [side['objects'] for side in witness['visible']]
        require(
            left['cast'] == right['cast'] and left['cmd']['color'] == right['cmd']['color'], 'colors differ'
        )
        require(
            left['cmd']['x'] != right['cmd']['x'] and witness['changed_inputs'] == ['priv'],
            'coordinate control missed',
        )
        print('PASS equal public pixels and color, different x, secret inputs only', flush=True)
        data['route']['witness'] = witness
        machine(work, text, witness['inputs'])
    if args.json:
        with args.json.open('x') as out:
            json.dump(
                dict(host=native_target(), unit='ns', warmup=2, results=data), out, sort_keys=True, indent=2
            )
            out.write('\n')


if __name__ == '__main__':
    main()
