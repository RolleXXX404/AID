"""Execute both compiler outputs for each changed program in the mixed flag corpus."""

from argparse import ArgumentParser
from collections import Counter
from io import BytesIO
from itertools import islice, product
from pathlib import Path
from random import Random
import re
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from model import run
from objectinfo import require
from verification.arithmetic.flag_identity import BASE
from verification.arithmetic.saved_flags import mixed
from verification.c11 import exercise
from verification.frontend import OUT, ROOT
from verification.native import native_target

HERE = Path(__file__).resolve()
INPUTS = (0, 1, 2, 3, 4, 8, 2**32 - 1)
HEADER = 'proc f(x:u32,y:u32,b:bool,t:view<u32,4>)->u32 uses[read(t)]{'


def baseline(folder, *, revision=BASE):
    archive = subprocess.check_output(
        ['git', '--no-replace-objects', 'archive', revision], cwd=ROOT, timeout=120
    )
    subprocess.run(['tar', '-x', '-f', '-'], cwd=folder, input=archive, check=True, timeout=120)
    subprocess.run(
        [
            'cargo',
            'build',
            '--release',
            '--offline',
            '--locked',
            '--example',
            'check_corpus',
            '--target-dir',
            'target',
        ],
        cwd=folder,
        timeout=360,
        check=True,
    )
    return folder / 'target/release/examples/check_corpus'


def compile_batch(binary, target, texts):
    payload = b''.join(f'{target} {len(s)}\n'.encode() + s.encode('ascii') for s in texts)
    data = BytesIO(subprocess.check_output([binary], input=payload, timeout=120))
    for _ in texts:
        line = data.readline()
        if re.fullmatch(rb'OK [0-9]+\n', line):
            size = int(line.split()[1])
            raw = data.read(size)
            require(size > 0 and len(raw) == size, 'incomplete IR')
            yield raw
        else:
            require(
                re.fullmatch(rb'E(?:10|12|16|17|24) [1-9][0-9]* [1-9][0-9]*\n', line),
                f'unexpected compiler response {line[:100]!r}',
            )
            yield None
    require(not data.read(1), 'trailing compiler response')


def differences(before, after):
    for seed, scale in ((513301, 1), (132701, 3)):
        rng = Random(seed)
        counts = Counter()
        for typed, count in ((False, 6000), (True, 12000)):
            stream = mixed(rng, typed, count * scale)
            while batch := list(islice(stream, 512)):
                a, b = (compile_batch(bin, 'aarch64', batch) for bin in (before, after))
                for source, old, new in zip(batch, a, b, strict=True):
                    if old is not None and new is not None and old != new:
                        require(source.startswith(HEADER), 'unexpected signature')
                        counts['changed_ir'] += 1
                        yield source
                    elif (old is None) != (new is None):
                        counts['new_admission' if old is None else 'new_refusal'] += 1
                    else:
                        counts['same_ir' if old else 'both_rejected'] += 1
        require(sum(counts.values()) == 18000 * scale, 'missing input program')
        print('Selection', seed, dict(counts), flush=True)


def oracle(root, sources):
    declarations, rows = [], []
    for i, source in enumerate(sources):
        module = compile_source(source)
        answers = []
        for x, y, b in product(INPUTS, INPUTS, (False, True)):
            answer = run(module, 'f', [x, y, b, [0, 1, 3, 7]])['result']
            require(type(answer) is int and 0 <= answer < 2**32, 'invalid reference result')
            answers.append(f'{answer}u')
        declarations.append(f'extern FlagTest old{i}, new{i};')
        rows.append(f'{{old{i},new{i},{{' + ','.join(answers) + '}},')
    contents = declarations + ['static const struct Trial trials[] = {'] + rows + ['};']
    (root / 'trials.inc').write_text('\n'.join(contents) + '\n', encoding='ascii')


def cohort(binary, target, sources, prefix):
    # Rename at source level, leaving all bodies and signatures untouched.
    texts = [s.replace('proc f(', f'proc {prefix}{i}(', 1) for i, s in enumerate(sources)]
    chunks = []
    for src, raw in zip(texts, compile_batch(binary, target, texts), strict=True):
        require(raw is not None, f'rejected renamed procedure on {target}')
        if prefix == 'new':
            require(compile_source(src, target).ir.encode() == raw, 'current frontends disagree')
        chunks.append(raw)
    return b'\n'.join(chunks).decode('ascii')


def compare(root, before, after, host, cross):
    sources = list(differences(before, after))
    require(sources, 'empty comparison')
    oracle(root, sources)
    print(f'PASS model: {len(sources)} procedures, {98 * len(sources)} results', flush=True)
    for target in TARGETS if cross else (host,):
        module = compile_source(sources[0], target)
        (root / 'arguments.h').write_text(interface(module, 'target-c'), encoding='ascii')
        versions = [
            cohort(bin, target, sources, prefix) for bin, prefix in ((before, 'old'), (after, 'new'))
        ]
        objects = [root / 'old.o', root / 'new.o']
        for level in range(4):
            for ir, out in zip(versions, objects, strict=True):
                out.write_bytes(emit_bundle(ir, target, level, no_builtins=True)['obj'])
            exercise(root, target, objects, cross, host, driver=HERE.with_suffix('.c'))
            print(f'PASS {target} O{level} calls per profile {196 * len(sources)}', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cross', action='store_true', help='also link for QEMU and Wasm32')
    args = parser.parse_args()
    candidate = OUT / 'release/examples/check_corpus'
    require(candidate.is_file(), 'build the release check_corpus example first')
    with TemporaryDirectory(prefix='aid-changed-flags-') as name:
        work = Path(name)
        control = work / 'before'
        control.mkdir()
        compare(work, baseline(control), candidate, native_target(), args.cross)


if __name__ == '__main__':
    main()
