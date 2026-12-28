#!/usr/bin/env python3
"""Exercise target order and concurrent emissions on the same LLVM library."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from aidllvm import emit_bundle
from bundle import listing_path
from check import compile_source
from objectinfo import inspect_elf, require
from verification.listings import sources


def main():
    references = json.loads((ROOT / 'reviewed.json').read_text(encoding='utf-8'))
    modules = dict(sources())
    cases = {}
    for target in ('aarch64', 'riscv64', 'x86_64'):
        for name, text in modules.items():
            cases[target, name] = compile_source(text, target).ir
    wasm = ('wasm32', 'ipc')
    schedule = list(cases) * 12 + [('x86_64', 'notify')] * 80 + [wasm] * 40
    cases[wasm] = compile_source(modules['ipc'], 'wasm32').ir
    expected = {}
    for (target, name), ir in cases.items():
        result = emit_bundle(ir, target)
        if target != 'wasm32':
            path = listing_path(name, target)
            require(result['asm'] == (ROOT / path).read_bytes(), f'{path}: wrong assembly')
            meta, _ = inspect_elf(result['obj'], target, references)
            require(all(f['reference'] == path for f in meta['functions']), f'{path}: wrong code')
        expected[target, name] = result

    def check(key):
        require(emit_bundle(cases[key], key[0]) == expected[key], f'state leaked into {key}')

    for seed in range(11, 17):
        order = schedule.copy()
        random.Random(seed).shuffle(order)
        workers = 3 if seed % 2 else 1
        if workers == 1:
            for case in order:
                check(case)
        else:
            with ThreadPoolExecutor(max_workers=workers) as pool:
                list(pool.map(check, order))
        print(f'PASS mixed targets: seed={seed} workers={workers} bundles={len(order)}', flush=True)


if __name__ == '__main__':
    main()
