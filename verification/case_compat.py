"""Opt-in local comparison of standalone AID files, including historical negative controls."""

from argparse import ArgumentParser
from collections import Counter
from contextlib import ExitStack, contextmanager
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from aidllvm import TARGETS, emit_bundle
from objectinfo import require
from verification.frontend import ROOT
from verification.local_control import BEFORE_PLANS, extract, release

BASE = '18d86d7b2b01bab187fb7f0d5d419e3d4a4dd182'
CONTROLS = {revision[:7]: revision for revision in (BASE, BEFORE_PLANS)}
PROJECTS = (
    'AID-Ark-1.0',
    'AID-Lab',
    'AID-Lumen-1.0',
    'AID-Mosaic',
    'AID-OnAir-1.0',
    'AID-Scope',
    'AID-Strata',
    'AID-vs-Rust',
    'Front',
    'Harbor',
    'Horizon',
    'Scan',
    'Serpent',
    'Tide',
    'Vesper',
)
MANIFEST = '3beb773d53d5e609e0e3be521a5007783fd2a5b358c6caf32561c83353cd398d'
FOCUS = {
    'AID-Ark-1.0/experiments/catalogue.aid',
    'AID-Strata/aid/fleet.aid',
    'AID-Strata/aid/floor.aid',
    'AID-Strata/aid/stream.aid',
    'Horizon/src/bracket.aid',
    'Tide/tests/previous/37-prism.aid',
}

# Keep the control compiler's imports disjoint from the candidate. A fixture
# supplies only AID text. No external build script or project driver runs.
WORKER = """
import sys,json,hashlib
sys.path.insert(0,sys.argv[1])
from check import compile_source
from syntax import AidError
from postcheck import group_claims
for line in sys.stdin:
    target,source=json.loads(line)
    try:
        with group_claims(int(sys.argv[2])):
            module=compile_source(source,target)
        print('OK',hashlib.sha256(module.ir.encode()).hexdigest(),flush=True)
    except AidError as ex:
        print(ex.code,ex.token.line,ex.token.col,flush=True)
"""


def fixtures(root):
    root = root.resolve()
    rows = {}
    digest = sha256()
    for name in PROJECTS:
        folder = root / name
        require(folder.is_dir() and not folder.is_symlink(), f'missing local project {name}')
        files = list(folder.glob('*.aid'))
        for leaf in ('src', 'aid', 'experiments', 'tests'):
            directory = folder / leaf
            if directory.is_dir() and not directory.is_symlink():
                files.extend(directory.rglob('*.aid'))
        for file in sorted(files):
            require(
                file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(folder),
                'expected local AID files',
            )
            key = file.relative_to(root).as_posix()
            data = file.read_bytes()
            digest.update(f'{sha256(data).hexdigest()}  {key}\n'.encode())
            rows[key] = data
    require(digest.hexdigest() == MANIFEST, 'unexpected set or version of local inputs')
    return rows


def rust(binary, body, group, target):
    output = subprocess.check_output(
        [binary, '--group-claims', str(group)], input=f'{target} {len(body)}\n'.encode() + body, timeout=600
    )
    stream = BytesIO(output)
    line = stream.readline()
    if re.fullmatch(rb'OK [0-9]+\n', line):
        size = int(line.split()[1])
        ir = stream.read()
        require(size == len(ir) > 0, 'wrong LLVM IR size')
        status = 'OK ' + sha256(ir).hexdigest()
    else:
        require(re.fullmatch(rb'E[0-9]+ [1-9][0-9]* [1-9][0-9]*\n', line), 'invalid Rust diagnostic')
        status = line.decode().strip()
        ir = None
    require(not stream.read(1), 'extra Rust response')
    return status, ir


def compiler(stack, path, group):
    # Keep one executable for the survey even if the working target is rebuilt.
    runner = Path(stack.enter_context(TemporaryDirectory(prefix='aid-runner-')))
    binary = runner / 'check_corpus'
    shutil.copy2(release(path, example=True), binary)
    worker = stack.enter_context(
        subprocess.Popen(
            [sys.executable, '-I', '-B', '-u', '-c', WORKER, path, str(group)],
            cwd=path,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
    )

    def run(body, target='aarch64'):
        require(target in TARGETS, 'unknown target')
        worker.stdin.write(json.dumps([target, body.decode('utf-8')]) + '\n')
        worker.stdin.flush()
        py = worker.stdout.readline().removesuffix('\n')
        require(
            re.fullmatch(r'OK [a-f0-9]{64}|E[0-9]+ [1-9][0-9]* [1-9][0-9]*', py), 'invalid Python response'
        )
        rs, ir = rust(binary, body, group, target)
        return py, rs, ir

    return worker, run


@contextmanager
def pair(group, base=BASE):
    with TemporaryDirectory(prefix='aid-files-') as name, ExitStack() as stack:
        folder = Path(name)
        extract(folder, base)
        old, first = compiler(stack, folder, group)
        new, second = compiler(stack, ROOT, group)
        yield first, second
        for worker in (old, new):
            worker.stdin.close()
            require(worker.wait(timeout=30) == 0, 'frontend worker failed')
            require(not worker.stdout.read(1), 'extra Python response')


def classify(first, second):
    # A timeout in either revision cannot hide a known mismatch elsewhere.
    decisions = []
    for py, rs, _ in (first, second):
        complete = {value for value in (py, rs) if not value.startswith('E74 ')}
        if len(complete) > 1:
            return 'mismatch'
        if complete:
            value = complete.pop()
            decisions.append('OK' if value.startswith('OK ') else value)
    if len(set(decisions)) > 1:
        return 'different_decision'
    if any(value.startswith('E74 ') for value in (*first[:2], *second[:2])):
        return 'unknown'
    if decisions[0] != 'OK':
        return 'same_refusal'
    return 'identical_ir' if first[2] == second[2] else 'changed_ir'


def status(counts):
    if any(counts[key] for key in ('mismatch', 'different_optimized', 'different_decision')):
        return 1
    return 3 if counts['unknown'] else 0


def compare_code(loc, left, right):
    print(f'IR {loc}: {len(left)} -> {len(right)} bytes')
    optimized = True
    for level in range(4):
        a, b = [emit_bundle(ir.decode('ascii'), 'aarch64', level, no_builtins=True) for ir in (left, right)]
        same = a['asm'] == b['asm'] and a['obj'] == b['obj']
        print(
            f'  O{level} object {len(a["obj"])} -> {len(b["obj"])} bytes, object and assembly equal={same}'
        )
        if level and not same:
            optimized = False
    return optimized


def survey(root, group, focus, base=BASE):
    cases = fixtures(root)
    if focus:
        cases = {k: v for k, v in cases.items() if k in FOCUS}
        require(cases.keys() == FOCUS, 'missing focused input')
    print(
        f'Local inputs {len(cases)}, {sum(map(len, cases.values()))} bytes, group={group}, control={base}'
    )
    print('Input manifest', MANIFEST, flush=True)
    counts = Counter()
    before = Counter()
    after = Counter()
    with pair(group, base) as (first, second):
        for number, (loc, body) in enumerate(cases.items(), 1):
            a, b, raw = first(body)
            c, d, other = second(body)
            before[a.split()[0], b.split()[0]] += 1
            after[c.split()[0], d.split()[0]] += 1
            result = classify((a, b, raw), (c, d, other))
            if result in ('mismatch', 'different_decision'):
                print(result.upper(), loc, a, b, c, d, flush=True)
            elif result == 'unknown':
                print(
                    'UNKNOWN',
                    loc,
                    [item.split()[0] if item.startswith('OK ') else item for item in (a, b, c, d)],
                    flush=True,
                )
            elif result == 'changed_ir':
                result = 'identical_optimized' if compare_code(loc, raw, other) else 'different_optimized'
            counts[result] += 1
            if number % 12 == 0 or number == len(cases):
                print(f'Checked {number}/{len(cases)} files', flush=True)
    require(sum(counts.values()) == len(cases), 'missing classification')
    print('Per-file comparison', dict(counts))
    print('Python/Rust control', dict(before))
    print('Python/Rust candidate', dict(after))
    return status(counts)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--group-claims', type=int, choices=range(1, 9), default=1)
    parser.add_argument('--baseline', choices=CONTROLS, default=BASE[:7])
    parser.add_argument('--focus', action='store_true', help='only the six earlier inconclusive inputs')
    args = parser.parse_args()
    sys.exit(survey(args.folder, args.group_claims, args.focus, CONTROLS[args.baseline]))
