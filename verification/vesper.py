#!/usr/bin/env python3
"""Read-only contract experiments on an external Vesper checkout. No browser, build scripts or kernel."""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import emit_bundle
from check import compile_source
from model import run
from mutation_model import paired
from mutation_sites import Body, digest
from objectinfo import require
from semantic_verify import jobs
from syntax import AidError
from verification.frontend import OUT
from verification.rust_frontend import Corpus

NATIVE = ('aarch64', 'riscv64', 'x86_64')


def compare(corpus, rust, profiles=('debug', 'release')):
    if rust:
        for mode in profiles:
            corpus.compare(OUT / mode / 'examples/check_corpus')


def reject(corpus, source):
    try:
        corpus.record(source)
    except AidError as ex:
        require(ex.code == 'E72' and ex.counterexample['cause'] == 'false', str(ex))
        return ex.counterexample
    raise ValueError('expected a false postcondition')


def same_code(original, stronger, targets):
    for target in targets:
        a, b = [compile_source(text, target).ir for text in (original, stronger)]
        require(a == b, f'raw IR changed for {target}')
        for opt in range(4):
            require(
                emit_bundle(a, target, opt) == emit_bundle(b, target, opt),
                f'code changed for {target} O{opt}',
            )
    print(f'PASS {4 * len(targets)} identical IR, assembly and object pairs', flush=True)


def with_priority(text):
    end = text.index('\n    ] {', text.index('proc dispatch('))
    conditions = (
        ',\n        result == Submit.BadPlane || result == Submit.Overflow => observed(epoch,1) == src.id,'
        '\n        result == Submit.Overflow => src.plane < 4'
    )
    return text[:end] + conditions + text[end:]


def concurrent_errors(bad):
    packet = dict(
        id=7, lens=0, x=0, z=0, plane=4 if 'P' in bad else 0, base=2**64 - 921600 if 'O' in bad else 0
    )
    work = dict(id=0, lens=0, x=0, z=0, start=0, end=0, target=0)
    log = dict(id=0, lens=0, plane=0, target=0)
    return [
        dict(row=packet, head=0xFFFFFFFF, next=0),
        dict(row=work, tail=0, next=1),
        dict(row=log, tail=0, next=1),
        dict(reads=[7, 8 if 'R' in bad else 7]),
        dict(reads=[7]),
        [13, 77, 121, 264],
    ]


def priority(text, rust):
    start = text.index('    guard last == id')
    plane = text.index('    let lane = request.plane;', start)
    offset = text.index('    let end = offset_checked(request.base', plane)
    end = text.index('    let target = table[', offset)
    groups = {'R': text[start:plane], 'P': text[plane:offset], 'O': text[offset:end]}
    labels = {'R': 'Submit.Revoked', 'P': 'Submit.BadPlane', 'O': 'Submit.Overflow'}
    c = Corpus()
    for keys in permutations('RPO'):
        candidate = text[:start] + ''.join(groups[k] for k in keys) + text[end:]
        module = c.record(candidate)
        different = False
        for bad in ('RP', 'RO', 'PO', 'RPO'):
            args = concurrent_errors(bad)
            result = run(module, 'dispatch', args)
            actual = next(k for k in keys if k in bad)
            different |= actual != bad[0]
            require(result['variant'] == labels[actual], 'unexpected failure priority')
            require(
                result['receipts']['src'] == args[0]
                and result['slots'] == {'job': args[1], 'log': args[2]},
                'failure changed an endpoint',
            )
            reads = [ev[1] for ev in result['events'] if ev[0] == 'acquire']
            require(reads == ['epoch', 'grant', 'epoch'], 'unexpected acquisition order')
        require(different == (candidate != text), 'missing simultaneous failure witness')
        if different:
            claim = reject(c, with_priority(candidate))['condition']
            require(claim in (23, 24), 'wrong priority clause')
        else:
            c.record(with_priority(candidate))
    compare(c, rust)
    print('PASS dispatch: 6 orders allowed, 5 differ, only RPO passes the two explicit priorities')
    same_code(text, with_priority(text), NATIVE)


def projection(text, rust):
    # The independent reference uses unsigned masked Q8 inputs and a clamp.
    y = '((horizon & 1023) + (((alt & 255) * (scale & 65535)) >> 8))'
    land = '(((h & 255) * (scale & 65535)) >> 8)'
    parts = [
        'result <= 360',
        f'({y} <= {land} => result == 0)',
        f'({y} > {land} && {y} - {land} < 360 => result == {y} - {land})',
        f'({y} > {land} && {y} - {land} >= 360 => result == 360)',
    ]
    start = text.index('{', text.index('proc scanline('))
    body = text[start:]
    wrong = body.replace('horizon & 1023', 'horizon & 1022', 1)
    require(body != wrong, 'missing horizon mask')
    plain = compile_source(text)
    changed = compile_source(text[:start] + wrong)
    c = Corpus()
    for separator in (' && ', ', '):
        prefix = text[:start] + 'ensures [' + separator.join(parts) + '] '
        require(c.record(prefix + body).ir == plain.ir, 'projection contract changed IR')
        witness = reject(c, prefix + wrong)
        args = [int(witness['inputs'][key]) for key in ('alt', 'h', 'scale', 'horizon')]
        alt, h, scale, horizon = args
        gain = scale & 65535
        expected = min(360, max(0, (horizon & 1023) + ((alt & 255) * gain >> 8) - ((h & 255) * gain >> 8)))
        require(run(plain, 'scanline', args)['result'] == expected, 'bad reference input')
        require(run(changed, 'scanline', args)['result'] != expected, 'wrong mask did not replay')
    compare(c, rust)
    print('PASS scanline: one or four claims, both mask mutations rejected and replayed')
    same_code(text, prefix + body, (*NATIVE, 'wasm32'))


def with_channels(text):
    anchor = '(dst[15] & 255) == bits(src[15],16,8)'
    require(text.count(anchor) == 1, 'changed convert16 contract')
    # Explicit fixture specification, independent of the implementation of rgba.
    clauses = []
    for i in range(16):
        checks = [f'bits(dst[{i}],24,8) == 255']
        for left, right in ((0, 16), (8, 8), (16, 0)):
            checks.append(f'bits(dst[{i}],{left},8) == bits(src[{i}],{right},8)')
        clauses.append(' && '.join(checks))
    return text.replace(anchor, anchor + ',\n' + ',\n'.join(clauses))


def channels(text, rust):
    loop = 'for k in 0..16 { store dst[k] = rgba(src[k]); }'
    require(text.count(loop) == 1, 'changed convert16 fixture')
    strong = with_channels(text)
    same_code(text, strong, (*NATIVE, 'wasm32'))
    rows = [f'store dst[{i}] = rgba(src[{i}]);' for i in range(16)]
    for src in (text, strong):
        require(
            compile_source(src).ir == compile_source(src.replace(loop, '\n'.join(rows))).ir,
            'explicit stores differ from the original loop',
        )
    for lane in range(16):
        c = Corpus()
        for bit in (0, 8, 16, 24):
            edits = rows.copy()
            edits[lane] = edits[lane][:-1] + f' ^ {1 << bit};'
            stores = '\n'.join(edits)
            for src, full in ((text, False), (strong, True)):
                variant = src.replace(loop, stores)
                endpoint = lane in (0, 15) and bit == 0
                if full or endpoint:
                    clause = reject(c, variant)['condition']
                    expected = (2 if lane == 0 else 3) if endpoint else lane + 4
                    require(clause == expected, 'wrong pixel diagnostic')
                else:
                    m = c.record(variant)
                    result = run(m, 'convert16', [[0] * 16, [0] * 16])
                    expected = [0xFF000000] * 16
                    expected[lane] ^= 1 << bit
                    require(result['objects']['dst'] == expected, 'pixel difference did not replay')
        compare(c, rust)
    print('PASS convert16: 2/64 versus 64/64 rejected, every accepted difference replayed', flush=True)


def reports(folder, queue, rust):
    groups = []
    for name in ('weak', 'dispatch'):
        report = json.loads((folder / f'{name}.json').read_text(encoding='utf-8'))
        src = report['source']
        require(
            digest(src) == report['source_sha256']
            and report['status'] == 'complete'
            and not report['truncated']
            and report['target'] == 'x86_64',
            'invalid saved scan',
        )
        if name == 'dispatch':
            require(src == queue, 'mismatched dispatch source')
        module = compile_source(src, 'x86_64')
        body = Body(src, module, 'dispatch')
        require(digest(src[: body.start]) == report['header_sha256'], 'header mismatch')
        generated, overflow = jobs(body, None, report['options']['operators'])
        require(not overflow and len(generated) == 200, 'different candidate set')
        rows = []
        for job, item in zip(generated, report['mutations'], strict=True):
            require(
                job.label == item['id']
                and job.change.operator == item['operator']
                and body.describe(job.change) == item['edits'],
                'edit mismatch',
            )
            changed = body.apply(job.change)
            require(digest(changed) == item['mutant_sha256'], 'body mismatch')
            rows.append((item, changed))
        groups.append((module, rows))
    counts = Counter()
    for pos in range(0, 200, 10):
        c = Corpus()
        for i in range(pos, pos + 10):
            variants = [rows[i] for _, rows in groups]
            first, second = [record for record, _ in variants]
            require(
                first['edits'] == second['edits'] and first['operator'] == second['operator'],
                'unpaired edit',
            )
            for (module, _), (item, src) in zip(groups, variants, strict=True):
                expected = item['frontends']['python']
                try:
                    other = c.record(src, 'x86_64')
                except AidError as ex:
                    require(
                        (ex.code, ex.token.line, ex.token.col)
                        == tuple(expected[k] for k in ('code', 'line', 'column')),
                        'changed diagnostic',
                    )
                    kind = 'contract_rejected' if ex.code == 'E72' else 'static_rejected'
                    require(
                        ex.code not in ('E74', 'E90', 'E76') and item['classification'] == kind,
                        'changed rejection',
                    )
                    if ex.code == 'E72':
                        require(
                            ex.counterexample['condition'] == expected['counterexample']['condition'],
                            'changed failing clause',
                        )
                    counts[kind] += 1
                else:
                    require(
                        item['classification'] == 'different' and expected['status'] == 'accepted',
                        'changed decision',
                    )
                    witness = paired(module, other, 'dispatch', item['witness']['input'])
                    require(witness == item['witness'] and witness['changed'], 'different trace')
                    a, b = (witness[key]['variant'] for key in ('original', 'mutant'))
                    counts['different'] += 1
                    counts['changed_returns'] += int(a != b)
                    counts['refusal_to_ready'] += int(a != 'Submit.Ready' and b == 'Submit.Ready')
        compare(c, rust, ('release',))
    require(
        counts
        == dict(
            static_rejected=168,
            different=116,
            contract_rejected=116,
            changed_returns=42,
            refusal_to_ready=10,
        ),
        f'changed classification counts: {counts}',
    )
    print(f'PASS 200 paired edits: {dict(counts)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument('--rust', action='store_true')
    parser.add_argument('--reports', action='store_true', help='also replay the two saved 200-case scans')
    args = parser.parse_args()
    folder = args.project / 'aid'
    queue = (folder / 'queue.aid').read_text(encoding='utf-8')
    terrain = (folder / 'terrain.aid').read_text(encoding='utf-8')
    priority(queue, args.rust)
    projection(
        terrain[terrain.index('fn clip_y') : terrain.index('// Convert row strips')].strip() + '\n',
        args.rust,
    )
    channels(terrain[terrain.index('fn rgba') : terrain.index('proc map_cell')], args.rust)
    if args.reports:
        reports(args.project / 'reports', queue, args.rust)


if __name__ == '__main__':
    main()
