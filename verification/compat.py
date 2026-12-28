#!/usr/bin/env python3
"""Compare acceptance, diagnostic codes, results and LLVM output with the pre-graph compiler."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = '37dcc98851f2c663b58097fdca8982983f462308'
TARGETS = ('aarch64', 'riscv64', 'x86_64', 'wasm32')


def corpus():
    from test_core import CASES

    for name in ('ipc', 'memory', 'ring', 'wire/msg_info', 'queue'):
        source = (ROOT / 'examples' / f'{name}.aid').read_text(encoding='utf-8')
        for target in TARGETS:
            yield name, target, source, []
    for name, (source, _) in CASES.items():
        yield name, 'aarch64', source, []
    for width in (32, 64):
        limit = (1 << width) - 1
        values = [0, 1, 7, 8, width - 1, width, limit - 1, limit]
        header = f'proc f(x:u{width})->u{width} uses [] {{ '
        limits = (0, 1, 7, 8, 31, 32, 63, 64, limit - 1, limit)
        for op, k, side, truth in product(('==', '!=', '<', '>', '<=', '>='), limits,
                                          (False, True), (False, True)):
            cond = f'x {op} {k}' if side else f'{k} {op} x'
            for expr in ('x + 1', 'x - 1', '1 << x', 'x * 2', 'x *% x', 'x ^ x', 'x >> 1'):
                yes, no = (expr, '0') if truth else ('0', expr)
                body = f'if {cond} {{ return {yes}; }} else {{ return {no}; }} }}'
                yield 'range', 'aarch64', header + body, values
        for op, target in product(('add', 'sub', 'mul'), TARGETS):
            body = f'let y={op}_checked(x,2) else {{return 0;}} return y; }}'
            yield 'checked', target, header + body, [0, 1, 2, limit // 2, limit - 1, limit]


def collect(path):
    sys.path[:0] = [str(path), str(ROOT / 'tests')]
    from check import compile_source
    from model import run
    from syntax import AidError

    records = []
    for name, target, source, inputs in corpus():
        try:
            # Compare the same pass configuration with the historical compiler.
            # The default and reference paths are compared separately below.
            if Path(path).resolve() == ROOT:
                module = compile_source(source, target, fuse_guards=False)
                current = compile_source(source, target)
                if current.ir != module.ir:
                    if name not in ('ring', 'queue'):
                        raise RuntimeError(f'unexpected guard optimization in {name}')
                    from verification.fusion import verify_example
                    verify_example(name, target, source)
            else:
                module = compile_source(source, target)
        except AidError as ex:
            records.append([name, target, source, ex.code, [], None])
        else:
            samples = [run(module, 'f', [x]) for x in inputs]
            records.append([name, target, source, 'OK', samples, module.ir])
    json.dump(records, sys.stdout)


def results(path):
    return json.loads(subprocess.check_output([sys.executable, '-B', __file__, '--collect', path],
                                              cwd=ROOT, timeout=120))


def main():
    sys.path.insert(0, str(ROOT))
    from aidllvm import emit

    with tempfile.TemporaryDirectory(prefix='aid-compat-') as tmp:
        # Only the three original Python modules are needed. Do not use the caller's HEAD.
        for file in ('check.py', 'model.py', 'syntax.py'):
            data = subprocess.check_output(['git', '--no-replace-objects', 'show',
                                            f'{REFERENCE}:{file}'], cwd=ROOT, timeout=30)
            (Path(tmp) / file).write_bytes(data)
        old = results(tmp)
        new = results(ROOT)

    accepted = changes = 0
    for before, after in zip(old, new, strict=True):
        name, target, source, status, _, ir = after
        if name == 'call':
            # The syntax now exists, but an exported procedure must not call itself.
            if (before[3],status) != ('E02','E78') or before[:3]!=after[:3] or before[4:]!=after[4:]:
                raise RuntimeError('expected only the call diagnostic to change from E02 to E78')
            print('PASS proc self-call still rejected: E02 -> E78')
            continue
        if before[:-1] != after[:-1]:
            raise RuntimeError(f'{target}: changed diagnostic or behavior: {source}')
        accepted += int(status == 'OK')
        if ir == before[-1]:
            continue
        if name != 'wire/msg_info':
            raise RuntimeError(f'{target}: unexpected IR change: {source}')
        changes += 1
        for opt in (1, 2, 3):
            if emit(ir, target, 'obj', opt) != emit(before[-1], target, 'obj', opt):
                raise RuntimeError(f'{target} O{opt}: optimized wire object changed')
    print(f'PASS vs {REFERENCE[:7]}: {len(old)} cases, {accepted} accepted, '
          f'{len(old) - accepted} rejected, {changes} wire IR changes, identical O1-O3 objects')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--collect':
        collect(Path(sys.argv[2]))
    else:
        main()
