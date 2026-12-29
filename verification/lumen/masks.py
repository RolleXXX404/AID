"""Verify the four Lumen mask reductions on Wasm and compare the seven loop policies."""

import argparse
import ast
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

import aidllvm
from bundle import generate
from check import compile_with_proofs
from loopir import POLICIES
from objectinfo import require
from verification.frontend import checked_ir
from verification.loops.packed_masks import verify
from verification.lumen import case, digest, output, report, stats


def variants(read):
    src = read('aid/raster.aid')
    flat = src[src.index('proc flat16') :]
    cases = dict(block=src[src.index('proc diff16') : src.index('proc flat16')], color=flat)
    # Read the two extra literal bodies without running the pinned compiler script.
    script = ast.parse(read('experiments/simd.py'))
    (table,) = [
        node.value
        for node in script.body
        if isinstance(node, ast.Assign)
        and any(isinstance(t, ast.Name) and t.id == 'variants' for t in node.targets)
    ]
    for label, expr in zip(table.keys, table.values, strict=True):
        key = ast.literal_eval(label)
        if key in cases:
            continue
        require(
            isinstance(expr, ast.BinOp)
            and isinstance(expr.op, ast.Add)
            and isinstance(expr.left, ast.Name)
            and expr.left.id == 'prefix',
            'unexpected variant form',
        )
        cases[key] = flat[: flat.index('    let mut changed')] + ast.literal_eval(expr.right)
    old = json.loads(read('reports/compare.json'))
    require(set(cases) == set(old) and len(old) == 4, 'missing reduction')
    for key, text in cases.items():
        require(digest(text.encode()) == old[key]['source_sha256'], 'different reduction source')
    return cases


def pack(read, root, objects):
    # Execute only a digest-pinned, source-only single-object packer in an
    # empty workspace. No .wasm or .o is copied from the supplied directory.
    tool = root / 'wasm.py'
    tool.write_bytes(read('tools/wasm.py', binary=True))
    subprocess.run([sys.executable, '-I', '-S', '-B', tool, *objects], check=True, cwd=root, timeout=60)


def build(read, root):
    rows = {}
    groups = []
    objects = []
    for key, text in variants(read).items():
        name = 'diff16' if key == 'block' else 'flat16'
        group = []
        rows[key] = {}
        original = None
        for mode in POLICIES:
            mod, proofs = compile_with_proofs(text, 'wasm32', loops=mode)
            (proof,) = proofs
            require(proof.conditions == 17, 'expected 17 clauses')
            original = original or proof.query
            require(proof.query == original, 'changed proof')
            raw = checked_ir(text, mod, True, simd='simd128')
            diagnose = mode in ('expand', 'auto', 'keep')
            files, rep = generate(
                mod,
                text.encode(),
                3,
                False,
                simd='simd128',
                explain_simd=diagnose,
                require_simd=[name] if mode in ('auto', 'keep') else [],
            )
            require(raw.encode() == files['raw.ll'], 'different build input')
            row = rep['simd']['functions'][name]
            obj = root / f'{key}-{mode}.o'
            obj.write_bytes(files['module.o'])
            objects.append(obj)
            group.append(obj.with_suffix('.wasm').name)
            rows[key][mode] = dict(
                status=row['status'],
                vector=row['vector_instructions'],
                opcodes=row['packed_opcodes'],
                proof=digest(original.encode()),
                remarks=row.get('remarks'),
            )
        groups.append(group)
        print(
            key,
            'O3 SIMD128 vector instructions',
            ' '.join(f'{m}={x["vector"]}' for m, x in rows[key].items()),
            flush=True,
        )
    pack(read, root, objects)
    for group, key in zip(groups, rows, strict=True):
        for file, (mode, row) in zip(group, rows[key].items(), strict=True):
            binary = (root / file).read_bytes()
            row.update(bytes=len(binary), sha256=digest(binary))
            if mode == 'auto':
                row['equivalence'] = verify(binary, key == 'block')
    print('PASS 4 straight-line linked Wasm bodies, exact masks UNSAT and 4 OR to XOR controls SAT')
    require(
        rows['block']['expand']['sha256'] == rows['block']['auto']['sha256'], 'two-input SLP path changed'
    )
    return groups, rows


def replay(rows, run):
    require(run['modules'] == len(rows) * len(POLICIES) and run['inputs'] == 8192, 'incomplete mask check')
    for key, group in zip(rows, run['raw'], strict=True):
        require(len(group) == len(POLICIES), 'missing loop policy')
        for mode, samples in zip(POLICIES, group, strict=True):
            require(len(samples) == run['rounds'] and all(t > 0 for t in samples), 'missing timing')
            rows[key][mode].update(
                ns_per_call=stats([t / run['calls'] for t in samples]),
                wins_vs_expand=sum(t < b for t, b in zip(samples, group[0], strict=True)),
            )
        print(
            key, 'ns/call', ' '.join(f'{m}={v["ns_per_call"]["median"]:.3f}' for m, v in rows[key].items())
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    parser.add_argument('--json', type=Path)
    parser.add_argument('--rounds', type=int, default=28)
    parser.add_argument('--calls', type=int, default=262144)
    parser.add_argument(
        '--reverse', action='store_true', help='reverse module instantiation and measurement slots'
    )
    args = parser.parse_args()
    require(
        args.rounds > 0
        and args.rounds % 14 == 0
        and 256 <= args.calls <= 1 << 24
        and args.calls % 256 == 0,
        'use whole rotations of 14 rounds and 256 to 2^24 calls in batches of 256',
    )
    output(args.json, args.lumen)
    read = case(args.lumen)
    with TemporaryDirectory(prefix='aid-mask-') as tmp:
        groups, rows = build(read, Path(tmp))
        if args.reverse:
            groups = [g[::-1] for g in groups[::-1]]
        payload = json.dumps(dict(groups=groups, rounds=args.rounds, calls=args.calls)).encode()
        raw = json.loads(
            subprocess.check_output(
                ['node', Path(__file__).with_suffix('.js')], cwd=tmp, input=payload, timeout=600
            )
        )
    if args.reverse:
        raw['raw'] = [g[::-1] for g in raw['raw'][::-1]]
        raw['reversed'] = True
    replay(rows, raw)
    report(
        args.json,
        llvm=aidllvm.version(),
        host=platform.machine(),
        affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None,
        policies=POLICIES,
        results=rows,
        run=raw,
    )
    print('PASS 8192 inputs for each of 28 modules, exact masks and read-only views')
    print('exit 0')


if __name__ == '__main__':
    main()
