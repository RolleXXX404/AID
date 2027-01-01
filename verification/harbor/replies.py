"""Replay all state/action pairs and check a stale acknowledgement in actual machine code."""

import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import TARGETS, emit_bundle
from check import compile_source
from finite_check import evaluate
from objectinfo import require
from proof_profile import Session
from verification.c11 import exercise
from verification.frontend import checked_ir
from verification.harbor import read_case
from verification.harbor.obligations import FIELDS, strengthened
from verification.native import native_target


def tables(result):
    graph = result['graph']
    states = graph['states']
    labels = list(result['actions'])
    require(len(states) == 319 and len(labels) == 12 and len(graph['edges']) == 1028, 'incomplete graph')
    columns = {name: i for i, name in enumerate(labels)}
    entries = [[0] * len(labels) for _ in states]
    for e in graph['edges']:
        source, column = e['source'], columns[e['action']]
        require(not entries[source][column], 'duplicate step')
        entries[source][column] = 1 + e['target']

    def literals(seq):
        return ','.join(str(i) + 'u' for i in seq)

    lines = [
        f'enum {{ STATE_COUNT={len(states)}, ACTION_COUNT={len(labels)} }};',
        'static const uint32_t commands[] = {' + literals(result['actions'].values()) + '};',
        'static const Aid_Pier vertices[STATE_COUNT] = {',
    ]
    for state in states:
        require(set(state) == set(FIELDS), 'record schema')
        lines.append('{' + ','.join(f'.{k}={state[k]}u' for k in FIELDS) + '},')
    lines.extend(['};', 'static const uint32_t successors[STATE_COUNT][ACTION_COUNT] = {'])
    lines.extend('{' + literals(row) + '},' for row in entries)
    return '\n'.join([*lines, '};', ''])


def check(source):
    files = read_case(source)
    raw = files['src/port.aid']
    reference = evaluate(raw, files['src/port.json'], rust=True, graph=True)
    require(reference['status'] == 'closed', 'incomplete reference')
    text = (
        strengthened(raw.decode())
        + '\n'
        + Path(__file__).with_name('obligations.aid').read_text(encoding='ascii')
    )
    with TemporaryDirectory() as work:
        folder = Path(work)
        data = tables(reference).encode('ascii')
        (folder / 'table.h').write_bytes(data)
        print(
            'PASS 319 x 12 nominal inputs, 1028 enabled, 2800 disabled, table',
            sha256(data).hexdigest(),
            flush=True,
        )
        for target in TARGETS:
            module = compile_source(text, target)
            ir = checked_ir(text, module, True)
            (folder / 'port.h').write_text(interface(module, 'target-c'), encoding='ascii')
            for level in range(4):
                blob = emit_bundle(ir, target, level, no_builtins=True)['obj']
                obj = folder / 'checked.o'
                obj.write_bytes(blob)
                exercise(
                    folder,
                    target,
                    [obj],
                    True,
                    native_target(),
                    driver=Path(__file__).with_name('obligations.c'),
                )
                print(
                    'PASS',
                    target,
                    level,
                    '15312 calls, blind 152, gap 20, premature 112, silent 112 per flawed reply policy',
                    len(blob),
                    sha256(blob).hexdigest(),
                    flush=True,
                )


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    with Session():
        check(args.source)
