"""Replay the private Harbor inputs with interval guards, contracts and named dispatch."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare as compare_abi
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from finite_check import evaluate
from model import run
from objectinfo import require
from proof_profile import Session
from syntax import AidError
from tool_reports import parse, same
from verification.c11 import exercise
from verification.frontend import OUT, checked_ir
from verification.harbor import read_case
from verification.harbor.graph import compare_trace, named
from verification.harbor.host import table
from verification.native import native_target
from verification.rust_frontend import Corpus

HERE = Path(__file__).resolve().parent
MAX = 2**32 - 1


def change(text, old, new, n=1):
    require(text.count(old) == n, 'unexpected Harbor source')
    return text.replace(old, new)


def variants(files):
    before = {k: files[f'src/{k}.aid'].decode('utf-8') for k in ('port', 'gate')}
    port = before['port']
    op = compile_source(port).domains['Op']
    port = named(port, {k.s: number for k, number in op.variants})
    for field, end, bounds in [('head', 4, '1..5'), ('tail', 3, '1..=3')]:
        port = change(
            port,
            f'guard s.{field} >= 1 else return 0;\n    guard s.{field} <= {end} else return 0;',
            f'guard s.{field} in {bounds} else return 0;',
        )
    gate = before['gate']
    start = gate.index('    when (input.command)')
    end = gate.index('    do {', start)
    reject = 'finish [cancel output, retain input] -> Pass.Invalid;'
    require(reject in gate[start:end], 'lost failure path')
    gate = (
        gate[:start]
        + '    guard input.command in 1..13 else {\n        '
        + reject
        + '\n    }\n'
        + gate[end:]
    )
    body_only = gate
    for old, new, n in (
        ('(input.command < 1 || input.command > 12)', 'input.command !in 1..13', 2),
        ('input.command >= 1 && input.command <= 12', 'input.command in 1..13', 1),
        ('reads(ready) >= 1 && reads(ready) <= TRIES', 'reads(ready) in 1..=TRIES', 1),
    ):
        gate = change(gate, old, new, n)
    return before, {'port': port, 'gate': gate}, body_only


def mutations(variants):
    corpus = Corpus()
    gate = variants['gate']
    markers = (
        ('guard input.command in 1..13', 'guard input.command in 1..12'),
        ('guard input.command in 1..13', 'guard input.command in 0..13'),
        ('guard input.command in 1..13', 'guard input.command !in 1..13'),
        ('when permit == 0', 'when permit != 0'),
        ('limit TRIES exhausted', 'limit 2 exhausted'),
        ('guard current == shift', 'guard current != shift'),
        ('output.command = input.command', 'output.command = wanted'),
    )
    tests = [(change(gate, a, b), 'E72') for a, b in markers]
    before_epoch = change(gate, '    let current = acquire(epoch);\n', '')
    tests.append((change(before_epoch, '    do {', '    let current = acquire(epoch);\n    do {'), 'E72'))
    tests.append((change(variants['port'], 'guard s.head in 1..5', 'guard s.head in 1..6'), 'E16'))
    tests.append((change(variants['port'], 'guard s.tail in 1..=3', 'guard s.tail in 1..=4'), 'E16'))
    for src, code in tests:
        try:
            corpus.record(src)
        except AidError as ex:
            require(ex.code == code, f'unexpected refusal {ex}')
            if code == 'E72':
                require(
                    ex.counterexample and ex.counterexample['cause'] == 'false', 'missing counterexample'
                )
        else:
            raise ValueError('mutation accepted')
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus')
    print('PASS mutations', dict(corpus.codes), flush=True)


def histories(before, after):
    original = compile_source(before)
    checked = compile_source(after)
    counts = Counter()
    # Enumerate every zero/nonzero pattern on all three attempts, plus
    # edge values that would betray a conversion to a signed comparison.
    for serial, cmd, stream, epoch, cursor in product(
        (8, 9), (*range(15), MAX), product((0, 1, MAX), repeat=3), (0, 7, MAX), (0, MAX)
    ):
        args = [
            dict(row=dict(serial=serial, command=cmd), head=cursor, next=(cursor + 1) & MAX),
            dict(row=dict(serial=11, command=99), tail=MAX - cursor, next=(-cursor) & MAX),
            dict(reads=list(stream)),
            epoch,
            8,
            7,
        ]
        x = run(checked, 'forward', args)
        require(x == run(original, 'forward', args), 'changed trace')
        used = next((i + 1 for i, v in enumerate(stream) if v), None)
        code = (
            1 if serial != 8 else 2 if not 1 <= cmd <= 12 else 3 if used is None else 4 if epoch != 7 else 0
        )
        events = x['events']
        obs = ['ready'] * (used or 3) + (['epoch'] if used else []) if code not in (1, 2) else []
        require([e[1] for e in events if e[0] == 'acquire'] == obs, 'wrong observations')
        require(
            [e[1] for e in events if e[0] == 'release'] == ([] if code else ['output', 'input']),
            'wrong releases',
        )
        require(x['result'] == code, 'wrong status')
        require(x['slots']['output']['row'] == args[1 if code else 0]['row'], 'wrong publication')
        require(x['receipts']['input']['head'] == args[0]['head' if code else 'next'], 'wrong head')
        require(x['slots']['output']['tail'] == args[1]['tail' if code else 'next'], 'wrong tail')
        counts[code] += 1
    require(set(counts) == set(range(5)), 'unexercised exit')
    print('PASS model', counts.total(), 'matching relay traces', dict(counts), flush=True)


def rings(folder, files, level):
    client = folder / 'rings.c'
    client.write_bytes(files['tools/rings.c'])
    subprocess.run(
        [
            'cc',
            '-std=c11',
            '-O2',
            '-Wall',
            '-Wextra',
            '-Werror',
            '-pthread',
            '-I.',
            'rings.c',
            f'gate{level}.o',
            f'port{level}.o',
            '-o',
            'relay',
        ],
        cwd=folder,
        check=True,
        timeout=60,
    )
    stats = parse(subprocess.check_output([folder / 'relay'], cwd=folder, timeout=60))
    require(same(stats, parse(files['reports/rings.json'])), 'different counters')
    print('PASS native three threads', level, stats, flush=True)


def machine(files, source, before, after, with_original_contract):
    host = native_target()
    require(host in ('aarch64', 'x86_64'), 'AArch64 or x86-64 native required')
    with TemporaryDirectory() as work:
        folder = Path(work)
        table(source, folder)
        for target in TARGETS:
            for name in ('port', 'gate'):
                if name == 'gate' and target == 'wasm32':
                    continue
                m = compile_source(after[name], target)
                prev = compile_source(before[name], target)
                compare_abi(m, interface(prev))
                old = checked_ir(before[name], prev, True)
                ir = checked_ir(after[name], m, True)
                if name == 'gate':
                    unchanged = compile_source(with_original_contract, target)
                    same_body = checked_ir(with_original_contract, unchanged, True)
                    require(ir == same_body, 'contract changed the relay')
                header = interface(m, 'target-c').encode('utf-8')
                (folder / 'module.h').write_bytes(header)
                if target == host:
                    (folder / f'{name}.h').write_bytes(header)
                print(
                    'PASS ABI, Python/Rust', target, name, 'raw bytes', len(old), '->', len(ir), flush=True
                )
                for level in range(4):
                    old_bundle = emit_bundle(old, target, level, no_builtins=True)
                    bundle = emit_bundle(ir, target, level, no_builtins=True)
                    obj = folder / f'{name}-{target}.o'
                    obj.write_bytes(bundle['obj'])
                    if target == host:
                        (folder / f'{name}{level}.o').write_bytes(bundle['obj'])
                    if name == 'gate':
                        require(
                            bundle == emit_bundle(same_body, target, level, no_builtins=True),
                            'proof changed bundle',
                        )
                        # The original body reads serial once, command at
                        # admission and command again while staging on success.
                        for artifact in (old_bundle, bundle):
                            require(
                                artifact['ir'].count(b'load atomic ') == 4
                                and artifact['ir'].count(b'load volatile ') == 3
                                and artifact['ir'].count(b'store atomic ') == 2,
                                'unexpected relay access count',
                            )
                        if target == 'aarch64':
                            require(
                                bundle['asm'].count(b'ldar\t') == 4 and bundle['asm'].count(b'stlr\t') == 2,
                                'missing relay atomic instructions',
                            )
                    exercise(
                        folder,
                        target,
                        [obj],
                        True,
                        host,
                        driver=HERE / ('gate.c' if name == 'gate' else 'rows.c'),
                    )
                    print(
                        'PASS',
                        name,
                        target,
                        level,
                        'bytes',
                        len(old_bundle['obj']),
                        '->',
                        len(bundle['obj']),
                        'same_object',
                        old_bundle['obj'] == bundle['obj'],
                        sha256(bundle['obj']).hexdigest(),
                        flush=True,
                    )
        for level in range(4):
            rings(folder, files, level)
        print(
            'PASS per profile: 4801 rows, 162 cursor boundary probes, 8192 relay calls on native/ELF targets',
            flush=True,
        )


def check(source, dest):
    files = read_case(source)
    before, after, body = variants(files)
    mutations(after)
    histories(before['gate'], after['gate'])
    spec = {**parse(files['src/port.json']), 'actions': 'Op'}
    manifest = json.dumps(spec, ensure_ascii=False).encode()
    report = evaluate(after['port'].encode(), manifest, graph=True, policy='pilot', rust=True)
    require(report['status'] == 'closed', 'incomplete graph')
    compare_trace(files, compile_source(after['port']), report)
    for step in ('blind', 'gap'):
        failure = evaluate(after['port'].encode(), manifest, step=step, rust=True)
        expected = parse(files[f'reports/{step}.json'])
        require(
            failure['status'] == 'violation'
            and same(failure['trace']['states'], expected['trace']['states']),
            'wrong failure path',
        )
    print('PASS named graph, pilot and both shortest failures', flush=True)
    machine(files, dest, before, after, body)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path, help='directory with the verified input and output rows')
    options = parser.parse_args()
    with Session():
        check(options.source, options.dest)
