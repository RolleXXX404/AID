"""Mosaic: compare named dispositions and stable overrides with the original code."""

from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import sys

from aidllvm import emit_bundle
from check import compile_source, compile_with_proofs
from loopir import Selection
from model import run
from objectinfo import require
from semantic_verify import checked
from verification.frontend import RUST, OUT, checked_ir
from verification.mosaic import case
from verification.rust_frontend import Corpus, token_changes
from test_named import NAMED, SIMPLE, INNER, SHARED, named_cases


def labelled(text):
    edits = [
        ('for i in 0..64 { dirty', 'compare_tiles: for i in 0..64 { dirty'),
        ('for i in 0..64 { spread', 'palette: for i in 0..64 { spread'),
    ]
    for old, new in edits:
        require(text.count(old) == 1, 'missing reduction')
        text = text.replace(old, new)
    return '// Labels, not line numbers, are selected by this profile.\n\n' + text


def named_finish(text):
    group = '[cancel tx, cancel log, retain src]'
    require(text.count(group) == 10, 'unexpected disposition count')
    text = text.replace('finish ' + group + ' ->', 'finish declined ->')
    text = text.replace('    let epoch =', '    finish declined = ' + group + ';\n    let epoch =')
    return text.replace('    do {', '    permit: do {')


def parser_controls():
    corpus = Corpus()
    for text, expected in named_cases():
        corpus.add(text)
        require(corpus.cases[-1][2].split()[0] == expected, 'wrong targeted result')
    for src in (SIMPLE, INNER, SHARED):
        for altered in token_changes(src, ('', ':', 'finish', '0', 'for', 'do')):
            corpus.add(altered)
    for mode in ('debug', 'release'):
        corpus.compare(OUT / mode / 'examples/check_corpus')
    options = Selection.parse('auto', ['grant=keep', 'difference=4'])
    for text in (NAMED, '// shifted\n' + NAMED):
        module = compile_source(text, loops=options)
        checked_ir(text, module, True, loops=options)
    for src, options in (
        (SIMPLE, ['bad=keep']),
        (SIMPLE + SIMPLE.replace('proc f', 'proc g'), ['reduce=4']),
        (SIMPLE, ['reduce=4', 'reduce=8']),
    ):
        result = subprocess.run(
            [RUST, 'raw', '-', *(f'--loop-at={k}' for k in options)],
            input=src,
            text=True,
            capture_output=True,
            timeout=60,
        )
        require(result.returncode and not result.stdout, 'ambiguous or invalid label was accepted')
    print(
        'PASS named retry and fixed loops survive comments, missing and ambiguous labels rejected',
        flush=True,
    )


def handoff(text):
    new = named_finish(text)
    old, a = compile_with_proofs(text)
    mod, b = compile_with_proofs(new)
    require(a[0].query == b[0].query and old.ir == mod.ir, 'finish changed IR or proof')
    for old_fragment, new_fragment, code in [
        ('publish tx, publish log', 'publish log, publish tx', 'E61'),
        ('stage log.tiles = tiles;', '', 'E32'),
        ('stage tx.base = base;', 'stage tx.base = epoch;', 'E72'),
        ('when grant == 0', 'when grant != 0', 'E72'),
        ('bytes >= 32 + tiles * 8', 'bytes > 32 + tiles * 8', 'E72'),
        ('guard grant == epoch', 'guard grant != epoch', 'E72'),
        ('guard (bytes & 3) == 0', 'guard (bytes & 1) == 0', 'E72'),
        ('cancel tx, cancel log', 'cancel log, cancel tx', 'E61'),
        ('cancel log, retain src', 'cancel log, consume src', 'E31'),
    ]:
        require(new.count(old_fragment) == 1, 'control moved')
        _, error, _ = checked(new.replace(old_fragment, new_fragment), 'aarch64', True)
        require(error and error.code == code, f'wrong diagnostic for {old_fragment}: {error}')
    print(
        'PASS handoff: 10 uses of one named finish, unchanged SMT, 9 controls rejected by both compilers',
        flush=True,
    )
    for target in ('aarch64', 'riscv64', 'x86_64'):
        option = Selection.parse('expand', ['permit=keep'])
        baseline = compile_source(text, target, loops='keep')
        proposal = compile_source(new, target, loops=option)
        src = checked_ir(text, baseline, True)
        dst = checked_ir(new, proposal, True)
        require(src == dst, 'changed compact IR')
        for level in range(4):
            require(emit_bundle(src, target, level) == emit_bundle(dst, target, level), 'changed object')
        print(f'PASS {target}: 4 object/IR/assembly pairs O0-O3', flush=True)
    counts = Counter()
    for (epoch, base, size, tiles, limit), stream in product(
        [
            (1, 0, 40, 1, 40),
            (1, 0, 32, 0, 32),
            (2, 0, 40, 1, 40),
            (1, 0, 36, 1, 40),
            (1, 0, 40, 1, 39),
            (1, 0, 260, 1, 1024),
        ],
        product((0, 1, 2), repeat=4),
    ):
        desc = dict(epoch=epoch, base=base, bytes=size, tiles=tiles)
        args = [
            dict(row=desc, head=2**32 - 1, next=0),
            dict(row=dict(epoch=0, base=0, bytes=0, tiles=0), tail=0, next=1),
            dict(row=dict(epoch=0, bytes=0, tiles=0, remaining=0), tail=5, next=6),
            dict(reads=list(stream)),
            1,
            limit,
        ]
        row = run(mod, 'handoff', args)
        require(row == run(old, 'handoff', args), 'changed model trace')
        counts[row['result']] += 1
    require(set(counts) == set(range(6)), 'missing outcome')
    print(
        f'PASS {counts.total()} matching concrete traces, all six statuses {dict(sorted(counts.items()))}',
        flush=True,
    )


def pixels(text):
    named = labelled(text)
    rows = []
    for src, opts in [
        (text, ['7:5=expand', '33:5=expand']),
        (named, ['compare_tiles=expand', 'palette=expand']),
    ]:
        selection = Selection.parse('auto', opts)
        m = compile_source(src, 'x86_64', loops=selection)
        ir = m.llvm_ir(simd=True, loops=selection)
        rs = subprocess.run(
            [RUST, 'raw', '-', '--target=x86_64', '--simd=sse2', *selection.arguments()],
            input=src,
            capture_output=True,
            text=True,
            timeout=300,
        )
        require(
            rs.returncode == 0 and not rs.stderr and rs.stdout == ir,
            'Rust pixels check failed or IR mismatch',
        )
        rows.append(ir)
        print(f'PASS pixels {opts}, two frontends', flush=True)
    require(rows[0] == rows[1], 'labels changed the chosen loops')
    for n in range(4):
        require(
            emit_bundle(rows[0], 'x86_64', n, simd='sse2')
            == emit_bundle(rows[1], 'x86_64', n, simd='sse2'),
            'code drift after relocating comments',
        )
    print('PASS original 7:5 and 33:5 vs labels on relocated source, 4 SSE2 build pairs', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 -m verification.mosaic.names AID-Mosaic')
    read = case(Path(sys.argv[1]))
    parser_controls()
    handoff(read('aid/handoff.aid'))
    pixels(read('aid/pixels.aid'))
