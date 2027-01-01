"""Time the compact and two-comparison capacity checks in the same native C11 loop."""

from math import ceil
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from aidllvm import emit
from check import compile_source
from objectinfo import require
from verification.bench_native import link, run, TESTS, ORDER
from verification.frontend import ROOT, checked_ir
from verification.native import native_target
from verification.size import measure, NAMES, CAPACITY

LABELS = ('split', 'interval', 'legacy', 'aid')
BLOCKS = 40
COUNT = 524288


def sources(folder):
    objects = {k: [] for k in LABELS}
    for path in sorted((ROOT / 'examples').glob('*.aid')):
        text = path.read_text(encoding='utf-8')
        compact = text.replace('guard n >= 1 else { return 0; }\n    guard n <= 256', 'guard n in 1..=256')
        for label in LABELS:
            enabled = label in ('legacy', 'aid')
            source = compact if label in ('interval', 'aid') else text
            m = compile_source(source, fuse_guards=enabled)
            ir = checked_ir(source, m, True, fuse_guards=enabled)
            obj = folder / (label + '-' + path.stem + '.o')
            obj.write_bytes(emit(ir, 'aarch64', 'obj', 2))
            objects[label].append(obj)
    records = {k: measure(v) for k, v in objects.items()}
    for name in NAMES:
        info = [records[k][name] for k in LABELS]
        require(info[2]['sha256'] == info[3]['sha256'], 'different fused symbol')
        if name not in CAPACITY:
            require(len({x['sha256'] for x in info}) == 1, 'unrelated function changed')
        else:
            print('PASS', name, 'symbol bytes', *(x['bytes'] for x in info), flush=True)
    return objects, records


def main():
    require(
        native_target() == 'aarch64' and len(os.sched_getaffinity(0)) == 1, 'pin to one Linux AArch64 CPU'
    )
    print('AArch64 O2 CPU', list(os.sched_getaffinity(0)), BLOCKS, 'blocks of', COUNT, flush=True)
    print('split and interval have fusion disabled, legacy and aid respectively enable it.')
    with TemporaryDirectory() as work:
        d = Path(work)
        objects, records = sources(d)
        # Change only the symbol prefixes of the four C11 dispatch tables.
        raw = (ROOT / 'verification/bench_native.c').read_text(encoding='ascii')
        prefixes = dict(zip(ORDER, LABELS, strict=True))
        driver = d / 'harness.c'
        adapted, n = re.subn(r'\b(' + '|'.join(ORDER) + ')_', lambda m: prefixes[m[1]] + '_', raw)
        require(n == 8, 'unexpected dispatch declarations')
        driver.write_text(adapted, encoding='ascii')
        checks = {}
        for reverse in (False, True):
            print(
                'link order reverse', reverse, 'ratios split/legacy, interval/aid, legacy/aid', flush=True
            )
            binary, addresses = link(d, objects, records, reverse, driver=driver)
            for name in CAPACITY:
                print(name, 'addresses mod 64', *[addresses[k + '_' + name] % 64 for k in LABELS])
            data = run(binary, BLOCKS, COUNT, TESTS, LABELS, ((0, 2), (1, 3), (2, 3)))
            for key, entry in data.items():
                require(
                    checks.setdefault(key, entry['checksum']) == entry['checksum'], 'changed linked results'
                )
                rows = entry['blocks_ns']
                p95 = [
                    round(sorted(col)[ceil(0.95 * BLOCKS) - 1] / COUNT, 3)
                    for col in zip(*rows, strict=True)
                ]
                print('p95', key, 'ns per iteration', p95, 'checksum', checks[key], flush=True)
                print('ns', key, rows, flush=True)


if __name__ == '__main__':
    main()
