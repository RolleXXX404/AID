"""Measure scalar boolean identities after checking the new and control programs."""

from argparse import ArgumentParser
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from aidllvm import TARGETS, emit_bundle
from check import compile_source
from model import run
from objectinfo import require
from verification.arithmetic.flag_cost import measure, process, programs
from verification.frontend import ROOT, checked_ir

BASE = '76d1e74ace659c05af4b1de71ad4f8c5fa64d684'
BARE = 'proc f(x:u32,a:view<u32,4>)->u32 uses[read(a)]{guard x<4 else return 7;return a[x];}'
CONTROL = """
import json,sys
sys.path.insert(0,sys.argv[1])
from check import compile_source
from model import run
source, targets, inputs = json.load(sys.stdin)
programs = [compile_source(source, target) for target in targets]
print(json.dumps([[m.ir for m in programs],[run(programs[0], 'f', pair) for pair in inputs]]))
"""


def compare(old, label, src):
    table = [17, 7, 0, 5]
    inputs = [[i, table] for i in (0, 1, 2, 3, 4, 17, 2**32 - 1)]
    baseline, outcomes = json.loads(
        subprocess.check_output(
            [sys.executable, '-I', '-B', '-c', CONTROL, str(old)],
            input=json.dumps([src, list(TARGETS), inputs]).encode(),
            timeout=120,
        )
    )
    digests = None
    for target, before in zip(TARGETS, baseline, strict=True):
        module = compile_source(src, target)
        raw = checked_ir(src, module, True)
        reference = checked_ir(BARE, compile_source(BARE, target), True)
        require(raw == reference, f'{label} differs from a single bounds check on {target}')
        if target == 'aarch64':
            digests = [sha256(ir.encode()).hexdigest() for ir in (before, raw)]
            for pair, previous in zip(inputs, outcomes, strict=True):
                i, _ = pair
                result = run(module, 'f', pair)
                require(
                    result == previous
                    and result['result'] == (table[i] if i < 4 else 7)
                    and len(result['events']) == int(i < 4),
                    f'wrong lookup for {i}',
                )
        for level in range(4):
            a, b = [emit_bundle(ir, target, level) for ir in (before, raw)]
            if level == 0:
                require(len(b['obj']) < len(a['obj']), 'no O0 reduction')
                print(
                    f'{label} {target} IR bytes {len(before)} -> {len(raw)}, '
                    f'O0 object bytes {len(a["obj"])} -> {len(b["obj"])}',
                    flush=True,
                )
            else:
                require(a['obj'] == b['obj'] and a['asm'] == b['asm'], f'changed {target} O{level} code')
    require(digests is not None, 'missing default target')
    return digests


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=20)
    options = parser.parse_args()
    if options.pairs < 1:
        parser.error('expected a positive pair count')
    print(f'Python {sys.version.split()[0]}, control {BASE}, {options.pairs} pairs after two warmup pairs')
    with TemporaryDirectory() as work, ExitStack() as stack:
        old = Path(work)
        archive = subprocess.check_output(
            ['git', '--no-replace-objects', 'archive', BASE, '--', '*.py', 'guide.txt'],
            cwd=ROOT,
            timeout=60,
        )
        subprocess.run(['tar', '-x', '-f', '-'], cwd=old, input=archive, check=True, timeout=60)
        cases = list(programs(False))
        digests = {
            label: compare(old, label, source) for label, source in cases if label.startswith('alias-')
        }
        print(
            'PASS 12 Python/Rust matches against a direct lookup, 36 unchanged O1-O3 object/assembly pairs'
        )
        print(
            'Milliseconds for the Python frontend. Columns are control and candidate. Ratio is control/candidate.'
        )
        before, after = process(stack, old), process(stack, ROOT)
        for label, source in cases:
            result = measure(before, after, source, options.pairs, expected=digests.get(label))
            print(label, json.dumps(result), flush=True)
        for task in (before, after):
            task.stdin.close()
            require(task.wait(timeout=30) == 0, 'measurement worker failed')


if __name__ == '__main__':
    main()
