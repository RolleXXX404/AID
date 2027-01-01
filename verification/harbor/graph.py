"""Verify the resolution histogram and every output against the native Harbor trace."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from aidllvm import TARGETS, emit_bundle
from check import compile_source
from finite_check import evaluate
from model import run
from objectinfo import require
from proof_profile import Session
from tool_reports import parse, same
from verification.frontend import ROOT, checked_ir
from verification.harbor import read_case


def named(text, actions):
    start = text.index('fn choose(')
    stop = text.index('proc pilot(', start)
    names = {code: key for key, code in actions.items()}

    def expand(m):
        code = int(m[2])
        return m[0] if not code else m[1] + f'code(Op.{names[code]});'

    ready = re.sub(r'(return |-> )([0-9]+);', expand, text[start:stop])
    require(ready.count('code(Op.') == 8, 'unexpected dispatcher shape')
    rest = (text[:start] + ready + text[stop:]).replace('if code != 3 {', 'if code != code(Op.Lift) {')
    require(rest.count('if code != code(Op.Lift) {') == 1, 'unknown conservation law')
    return rest


def compare_trace(files, module, report):
    cross = parse(files['reports/cross.json'])
    policy = report['policy']
    graph = report['graph']
    states = graph['states']
    columns = [field.name.s for field in module.records['Pier'].fields]
    require(
        len(states) == 319 and len(graph['edges']) == 1028 and report['attempts'] == 3828, 'wrong graph'
    )
    require(
        policy['status'] == 'terminates'
        and policy['histogram'] == cross['pilot_steps']
        and policy['max_steps'] == cross['max_pilot_steps'] == 15,
        'wrong policy distances',
    )
    require(max(graph['depths']) == cross['depth'] == 23 and graph['initial'] == [0], 'wrong reachability')
    actions = report['actions']
    outgoing = {(r['source'], actions[r['action']]): r['target'] for r in graph['edges']}
    require(len(outgoing) == 1028, 'inconsistent edge labels')
    pilots = [run(module, 'pilot', [s])['result'] for s in states]
    output = bytearray()

    def emit(s, rc, law, choice):
        output.extend(struct.pack('<12I', *(s[k] for k in columns), rc, law, choice))

    for i, state in enumerate(states):
        n = graph['policy_steps'][i]
        if n == 0:
            require(run(module, 'done', [state])['result'] == 1, 'nonterminal zero distance')
        else:
            require(graph['policy_steps'][outgoing[i, pilots[i]]] == n - 1, 'distance not decreasing')
        for action in actions.values():
            j = outgoing.get((i, action))
            if j is None:
                emit(state, 1, 0, pilots[i])
            else:
                emit(states[j], 0, 0, pilots[j])
        for invalid in [0, 13, 2**32 - 1]:
            # Outside the declared alphabet. The native harness checks
            # no writes, status 1 and unchanged pilot for these probes.
            emit(state, 1, 0, pilots[i])
    for key in ('gap', 'blind'):
        trace = parse(files[f'reports/{key}.json'])['trace']
        for k, state in enumerate(trace['states'][1:]):
            emit(
                state,
                0,
                run(module, 'inventory', [state])['result'],
                run(module, 'pilot', [state])['result'],
            )
    digest = sha256(output).hexdigest()
    require(digest == cross['sha256'] and len(output) == 230448, 'inconsistent output stream')
    loop = graph['cycle']
    require(loop and loop['states'][0] == loop['states'][-1], 'expected unrestricted cycle')
    for s, a, t in zip(loop['states'][:-1], loop['actions'], loop['states'][1:], strict=True):
        require(outgoing[s, actions[a]] == t, 'cycle not in graph')
    print(
        'PASS 4801 predicted output rows',
        digest,
        'cycle',
        loop,
        'histogram',
        policy['histogram'],
        flush=True,
    )
    return bytes(output)


def controls(files, raw, manifest):
    program = (
        raw
        + b"""
proc restart(s:loan Pier)->u32 uses[read(s)]{
    if s.phase==DOWN {return code(Op.Boot);}
    return code(Op.PowerOff);
}
proc missing(s:loan Pier)->u32 uses[read(s)]{return 13;}
"""
    )
    for name, want in [('restart', 'cycle'), ('missing', 'unavailable')]:
        result = evaluate(program, manifest, rust=True, policy=name)
        check = result['policy']
        require(
            result['status'] == 'violation'
            and result['model_status'] == 'closed'
            and check['status'] == want
            and 'histogram' not in check,
            'bad policy accepted',
        )
        if want == 'cycle':
            require(check['witness']['actions'] == ('PowerOff', 'Boot'), 'wrong cycle')
        else:
            require(check['unavailable'] == {'action': None, 'code': 13}, 'wrong missing command')
        print('PASS', name, want, check['witness']['actions'], flush=True)
    for name, want in [('gap', 'violation'), ('blind', 'violation'), ('operate', 'unknown')]:
        limit = {'depth': 1} if want == 'unknown' else {}
        result = evaluate(raw, manifest, rust=True, graph=True, step=name, policy='pilot', overrides=limit)
        require(
            result['status'] == want
            and result['policy']['status'] == 'unchecked'
            and result['graph'] is None,
            'unjustified policy conclusion',
        )
        if result['trace']:
            ref = parse(files[f'reports/{name}.json'])['trace']
            require(same(result['trace']['states'], ref['states']), 'different failure states')
        print('PASS', name, want, 'no complete graph or recovery', flush=True)


def erasure(files, before, after):
    for target in TARGETS:
        left = compile_source(before, target)
        right = compile_source(after, target)
        raw = checked_ir(after, right, True)
        require(left.ir == raw and raw.encode() == files[f'build/{target}/raw.ll'], 'different IR')
        for level in range(4):
            a = emit_bundle(left.ir, target, level, no_builtins=True)
            b = emit_bundle(raw, target, level, no_builtins=True)
            require(a == b, 'different code from named actions')
        print(
            'PASS',
            target,
            'named choices and conservation law: same IR, assembly, object O0-O3',
            flush=True,
        )


def check(source, out):
    files = read_case(source)
    raw = files['src/port.aid']
    spec = parse(files['src/port.json'])
    module = compile_source(raw.decode())
    code = named(raw.decode(), {k.s: n for k, n in module.domains['Op'].variants})
    manifest = (json.dumps({**spec, 'actions': 'Op'}, ensure_ascii=False, indent=2) + '\n').encode()
    calls = Counter()

    def measured(module, name, args, **kw):
        calls[name] += 1
        return run(module, name, args, **kw)

    with patch('finite_abi.run', measured):
        r = evaluate(code.encode(), manifest, rust=True, policy='pilot', graph=True)
    require(r['status'] == 'closed' and r['action_enum'] == 'Op', 'unexpected result')
    mapping = {k[0].lower() + k[1:]: v for k, v in r['actions'].items()}
    require(tuple(mapping.items()) == tuple(spec['actions'].items()), 'different action codes or ordering')
    require(calls['operate'] == 3828 and calls['pilot'] == 318, 'extra step or policy execution')
    print('PASS one traversal', dict(calls), flush=True)
    compare_trace(files, module, r)
    base = evaluate(raw, files['src/port.json'], rust=True)
    require(same(base, parse(files['reports/operate.json'])), 'old report changed')
    controls(files, raw, manifest)
    erasure(files, raw.decode(), code)
    with TemporaryDirectory() as work:
        path = Path(work) / 'named.aid'
        spec_path = Path(work) / 'actions.json'
        path.write_text(code, encoding='utf-8')
        spec_path.write_bytes(manifest)
        cmd = [ROOT / 'aid', 'model', path, '--rust', '--spec', spec_path, '--graph', '--policy', 'pilot']
        report = Path(work) / 'graph.json'
        subprocess.run([*cmd, '-o', report], timeout=120, check=True)
        require(same(r, parse(report.read_bytes())), 'CLI differs from library')
        replay = parse(subprocess.check_output([*cmd, '--replay', report], timeout=120))
        require(replay.pop('reproduced') and same(r, replay), 'bad replay')
        print('PASS CLI exact graph and policy replay', flush=True)
        if out:
            require(not out.resolve().is_relative_to(source.resolve()), 'leave the case unchanged')
            out.mkdir()
            for item in (path, spec_path, report):
                (out / item.name).write_bytes(item.read_bytes())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument(
        '--out', type=Path, help='write the checked local variant and graph to a new directory'
    )
    args = parser.parse_args()
    with Session():
        check(args.source, args.out)
