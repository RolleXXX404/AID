#!/usr/bin/env python3
"""Measure leaf symbols from the same retry bodies before and after direct CFG edges.

Requires the identified ancestor in the local language repository. No fetch,
no timing inference, and no use of aid-core.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from aidllvm import emit, version
from audit import closed
from check import compile_source
from objectinfo import inspect_elf, require
from test_history import RETRY, WEAK, without_contracts
from verification.frontend import checked_ir

BASE = '35c69d31c15126c527a4a8f770fb1ba9aedd827f'
TARGETS = ('aarch64', 'riscv64', 'x86_64')


def original(inputs):
    files = (
        'abi.py',
        'aidllvm.py',
        'aidopt.py',
        'check.py',
        'choices.py',
        'flow.py',
        'flowcheck.py',
        'lower.py',
        'namespaces.py',
        'ownership.py',
        'postcheck.py',
        'solver_bridge.py',
        'syntax.py',
    )
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_ALLOW_PROTOCOL='file')
    with tempfile.TemporaryDirectory(prefix='aid-historical-') as tmp:
        for name in files:
            data = subprocess.check_output(
                ['git', '--no-replace-objects', 'show', f'{BASE}:{name}'], cwd=ROOT, env=env, timeout=30
            )
            (Path(tmp) / name).write_bytes(data)
        code = """import json,sys
sys.path.insert(0,sys.argv[1])
from check import compile_source
print(json.dumps([compile_source(source, target).ir for target,source in json.load(sys.stdin)]))
"""
        process = subprocess.run(
            [sys.executable, '-I', '-B', '-c', code, tmp],
            input=json.dumps(inputs),
            text=True,
            capture_output=True,
            env=env,
            cwd=tmp,
            timeout=120,
        )
        require(not process.returncode, process.stderr)
        return json.loads(process.stdout)


def measure(ir, target, level):
    data = emit(ir, target, 'obj', level)
    closed(data)
    obj, _ = inspect_elf(data, target, {})
    return {f['name']: f['bytes'] for f in obj['functions'] if f['global_symbol']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    observe = (ROOT / 'examples/systems/observe.aid').read_text(encoding='ascii')
    submit = (ROOT / 'examples/systems/submission.aid').read_text(encoding='ascii')
    helpers, proc = observe.split('proc observe_cq', 1)
    original_observer = helpers + 'proc observe_cq' + without_contracts(proc)
    sources = [
        (target, src, annotated)
        for target in TARGETS
        for src, annotated in [(WEAK, RETRY), (original_observer, observe), (submit, submit)]
    ]
    baseline = original([(target, src) for target, src, _ in sources])
    print(f'LLVM {version()}, function bytes, same inputs, {BASE} -> local')
    for (target, source, full), before in zip(sources, baseline, strict=True):
        after = checked_ir(source, compile_source(source, target), args.rust)
        strong = checked_ir(full, compile_source(full, target), args.rust)
        require(after == strong, 'history changed the executable IR')
        for level in range(4) if source == submit else (1, 2, 3):
            old = measure(before, target, level)
            new = measure(after, target, level)
            require(old.keys() == new.keys(), 'changed public symbols')
            for name in old:
                print(f'{target} O{level} {name} {old[name]} -> {new[name]} ({new[name] - old[name]:+})')


if __name__ == '__main__':
    main()
