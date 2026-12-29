"""Mosaic O3 on AArch64 NEON and Wasm SIMD128. Only rebuild checked source."""

from collections import Counter
import csv
import json
import os
from pathlib import Path
import platform
import shutil
from statistics import median
from tempfile import TemporaryDirectory
import sys

from aidllvm import emit_bundle, version
from aidwindow.compiler import build, link_wasm
from audit import closed
from loopir import Selection
from objectinfo import require
from verification.lumen import digest, output, stats
from verification.lumen.bench import sensors, text
from verification.lumen.execution import run
from verification.mosaic import case, MANIFEST
from verification.native import native_target

HERE = Path(__file__).resolve().parent
MODES = ('auto', '4', 'expand', 'mixed')
ROUTES = ('flat', 'gather', 'window')
REQUESTS = ['mos_diff.next=8x8', 'mos_diff.prev=8x8', 'mos_pack.tile=8x8']


def compile_pixels(source, target, mode):
    loops = mode if mode != 'mixed' else Selection.parse('auto', ['7:5=expand', '33:5=expand'])
    report, files = build(source, REQUESTS, target=target, opt=3, loops=loops, simd='auto')
    require(report['raw_ir_agreement'] and report['contracts']['queries'] == 265, 'incomplete Mosaic proof')
    print(
        'PASS', target, mode, '265 source claims + 8 address claims, Python and Rust IR equal', flush=True
    )
    return files


def prepare(files, target):
    ref = emit_bundle(files['flat.ll'].decode('ascii'), target, 3, simd='auto')['obj']
    if target != 'wasm32':
        closed(ref)
    meta = dict(
        flat_object=digest(ref),
        window_object=digest(files['module.o']),
        address_smt_bytes=len(files['address-u32-8x8.smt2']),
    )
    return ref, meta


def objects(folder, producer):
    inputs = []
    info = {}
    for i, mode in enumerate(MODES):
        files = producer('aarch64', mode)
        ref, meta = prepare(files, 'aarch64')
        info[mode] = meta
        public = (
            files['binding.rs']
            .decode('ascii')
            .replace('link_name="aid_window_', f'link_name="p{i}_aid_window_')
        )
        (folder / f'm{i}.rs').write_text(public)
        for label, obj, names in [
            ('flat', ref, ['mos_diff', 'mos_pack', 'mos_paint']),
            ('window', files['module.o'], ['aid_window_mos_diff', 'aid_window_mos_pack', 'mos_paint']),
        ]:
            local = folder / f'{label}{i}.o'
            (folder / 'input.o').write_bytes(obj)
            args = [
                f'--redefine-sym={name}=p{i}_{name if label == "flat" or name != "mos_paint" else "other_paint"}'
                for name in names
            ]
            run(folder, 'objcopy', *args, 'input.o', local)
            body = text(obj, 'aarch64')
            require(text(local.read_bytes(), 'aarch64') == body, 'renaming changed text')
            meta[label + '_text_bytes'] = len(body)
            inputs.append(local)
    return inputs, info


def summarize(data):
    rows = list(csv.DictReader(data.decode('ascii').splitlines()))
    require(len(rows) == 3 * 24 * 12, 'incomplete run')
    results = {}
    for step in (0, 8, 1):
        block = [r for r in rows if int(r['step']) == step]
        require(
            len(block) == 24 * 12 and len({r['checksum'] for r in block}) == 1, 'wrong traffic or checksum'
        )
        for n in range(24):
            batch = block[n * 12 : (n + 1) * 12]
            require(
                {int(r['round']) for r in batch} == {n}
                and {int(r['index']) for r in batch} == set(range(12)),
                'bad pair',
            )
        group = results[str(step)] = {}
        for i in range(12):
            chosen = [r for r in block if int(r['index']) == i]
            require(
                Counter(int(r['position']) for r in chosen) == Counter(list(range(12)) * 2),
                'unbalanced positions',
            )
            ns = [int(r['ns']) for r in chosen]
            require(min(ns) > 0, 'nonpositive timing')
            policy = group.setdefault(MODES[i // 3], {})
            key = ROUTES[i % 3]
            row = policy[key] = dict(raw_ns=ns, us_per_frame=stats([t / 1000 for t in ns]))
            if key == 'window':
                ratios = [a / b for a, b in zip(policy['gather']['raw_ns'], ns, strict=True)]
                row.update(versus_gather=median(ratios), wins=sum(r > 1 for r in ratios))
        fastest = {
            key: min(MODES, key=lambda mode: group[mode][key]['us_per_frame']['median']) for key in ROUTES
        }
        print(
            'PASS step',
            step,
            'best medians (us)',
            ' '.join(f'{k}={v}/{group[v][k]["us_per_frame"]["median"]:.2f}' for k, v in fastest.items()),
            flush=True,
        )
    return results


def native(folder, producer, cpu):
    inputs, info = objects(folder, producer)
    shutil.copyfile(HERE / 'mosaic.rs', folder / 'mosaic.rs')
    result = dict(width=1024, height=512, left_pitch=1056, right_pitch=1051, tiles=8192, metadata=info)
    for order, paths in (('forward', inputs), ('reverse', inputs[::-1])):
        exe = folder / order
        run(
            folder,
            'rustc',
            '--edition',
            '2024',
            '-O',
            '--deny',
            'warnings',
            'mosaic.rs',
            *(f'-Clink-arg={path}' for path in paths),
            '-o',
            exe,
        )
        before = sensors(cpu)
        rows = run(folder, exe)
        after = sensors(cpu)
        result[order] = dict(before=before, after=after, traffic=summarize(rows))
    return result


def web(folder, producer):
    files = producer('wasm32', 'auto')
    ref, meta = prepare(files, 'wasm32')
    (folder / 'flat.wasm').write_bytes(
        link_wasm(ref, {k: dict(symbol=k) for k in ('mos_diff', 'mos_pack')})
    )
    for file in ('module.wasm', 'binding.cjs'):
        (folder / file).write_bytes(files[file])
    raw = run(folder, 'node', HERE / 'mosaic.cjs')
    bench = json.loads(raw)
    for item in bench['traffic'].values():
        for key in ('window', 'gather', 'grid'):
            row = item[key]
            require(len(row['raw_ns']) == 24 and min(row['raw_ns']) > 0, 'missing JS samples')
            row['ms_per_frame'] = stats([n / 1e6 for n in row['raw_ns']])
        for key in ('window', 'grid'):
            ratios = [a / b for a, b in zip(item['gather']['raw_ns'], item[key]['raw_ns'], strict=True)]
            item[key].update(versus_gather=median(ratios), wins=sum(r > 1 for r in ratios))
            print(
                f'PASS Node {key}: {item["changed"]} changed tiles, {item["gather"]["copied_bytes"]} vs 0 copied bytes per frame pair, {median(ratios):.2f}x',
                flush=True,
            )
    return dict(**meta, **bench)


def measure(source, producer, path):
    require(
        native_target() == 'aarch64' and len(os.sched_getaffinity(0)) == 1, 'pin to one Linux AArch64 core'
    )
    (cpu,) = os.sched_getaffinity(0)
    with TemporaryDirectory() as name:
        work = Path(name)
        tools = {
            p: run(work, p, '--version').decode().splitlines()[0] for p in ('rustc', 'node', 'wasm-ld')
        }
        data = dict(
            manifest=MANIFEST,
            source=digest(source),
            cpu=cpu,
            platform=platform.machine(),
            llvm=version(),
            tools=tools,
            neon=native(work, producer, cpu),
            simd128=web(work, producer),
        )
    with path.open('x') as out:
        json.dump(data, out, indent=2, sort_keys=True)
        out.write('\n')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: taskset -c CPU python3 -m verification.windows.mosaic AID-Mosaic NEW.json')
    folder, path = map(Path, sys.argv[1:])
    output(path, folder)
    source = case(folder)('aid/pixels.aid', binary=True)
    measure(source, lambda target, mode: compile_pixels(source, target, mode), path)
