"""A stock predicate is not a reachability certificate. Exercise both on Harbor."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from casecheck import evaluate
from check import compile_source
from model import run
from objectinfo import require
from proof_profile import Session
from tool_reports import parse, same
from verification.frontend import ROOT
from verification.harbor import read_case


def exercise(source, output):
    files = read_case(source)
    raw = files['src/port.aid']
    spec = files['src/port.json']
    report = files['reports/blind.json']
    prior = parse(report)['trace']['states'][-2]
    module = compile_source(raw.decode())
    laws = ('fifo', 'inventory', 'possible')

    def both(**options):
        return evaluate(raw, 'operate', against='blind', rust=True, **options)

    # A previous ticket cannot still be stamped after head advances.
    impossible = {**prior, 'stamp': 1}
    require(
        all(run(module, n, [impossible])['result'] == 0 for n in laws), 'control needs all individual laws'
    )
    plausible = both(args=[impossible, 8], where=laws, max_shrinks=0)
    require(plausible['status'] == 'difference', 'incorrect control')
    try:
        both(model=spec, args=[impossible, 8], where=laws)
    except ValueError as ex:
        require('unreachable' in str(ex), 'wrong error for an impossible stamp')
    else:
        raise ValueError('impossible stamp admitted')
    print(
        'PASS fifo, inventory and possible all accept the stale stamp. Reachability rejects it', flush=True
    )
    records = {}
    for name, count, opts in [
        ('all commands', 896, {}),
        ('enabled', 234, dict(enabled_only=True)),
        ('trace', 1, dict(trace_report=report, where=laws)),
    ]:
        start = perf_counter()
        r = both(model=spec, **opts)
        require(r['status'] == 'difference' and r['checked'] == count, 'unexpected search order')
        require(r['model']['states'] == 319 and r['model']['transitions'] == 1028, 'incomplete model')
        for side in ('original', 'reduced'):
            w = r[side]
            route = w['prefix']
            require(
                w['args'] == [prior, 8] and route['same_states'] and route['enabled'], 'lost original state'
            )
            require(
                route['codes'] == [1, 2, 3, 4, 6, 2, 3, 4, 5] and route['action'] == 'returnL',
                'different event stream',
            )
            require([w[k]['result'] for k in ('left', 'right')] == [0, 0], 'different codes')
            require([w[k]['objects']['s']['head'] for k in ('left', 'right')] == [2, 3], 'lost B2')
            require(same(route['states'], parse(report)['trace']['states'][:-1]), 'different prefixes')
        print(
            'PASS',
            name,
            r['checked'],
            'comparisons',
            r['model']['rejected_shrinks'],
            'excluded reductions',
            r['reduced']['prefix']['codes'],
            'then 8. Both 0, heads 2 and 3.',
            round(perf_counter() - start, 3),
            's',
            flush=True,
        )
        records[name] = r
    equal = both(observe='result', model=spec)
    require(
        equal['status'] == 'sampled' and equal['checked'] == 3828 and not equal['proves_equivalence'],
        'wrong result-only comparison',
    )
    print('PASS all 3828 status-only comparisons agree, no equivalence claim', flush=True)
    sample = evaluate(raw, 'operate', model=spec, enabled_only=True, where=laws, rust=True)
    require(
        sample['status'] == 'generated' and sample['checked'] == 1028 and sample['model']['states'] == 319,
        'lost an enabled command',
    )
    require(all(v['output']['result'] == 0 for v in sample['cases']), 'disabled command generated')
    print(
        'PASS all',
        sample['checked'],
        'enabled inputs, checked laws, compact parent records',
        len(sample['model']['index']),
        flush=True,
    )
    with TemporaryDirectory() as work:
        d = Path(work)
        stream = d / 'violation.json'
        stream.write_bytes(report)
        result = d / 'case.json'
        cmd = [
            ROOT / 'aid',
            'cases',
            source / 'src/port.aid',
            '--proc',
            'operate',
            '--against',
            'blind',
            '--model',
            source / 'src/port.json',
            '--from-trace',
            stream,
            '--rust',
        ]
        for n in laws:
            cmd += ['--where', n]

        def call(flag, rc):
            r = subprocess.run([*cmd, flag, result], capture_output=True, timeout=120)
            require(
                r.returncode == rc and (not r.stderr if rc == 1 else not r.stdout), 'wrong command status'
            )
            return r

        call('-o', 1)
        repeated = parse(call('--replay', 1).stdout)
        require(repeated.pop('reproduced') and same(records['trace'], repeated), 'case replay mismatch')
        bad = parse(report)
        bad['trace']['states'][-2]['stamp'] = 1
        stream.write_text(json.dumps(bad))
        call('--replay', 2)
        print('PASS CLI exact comparison from trace and refusal after changing one prior state', flush=True)
        if output:
            require(not output.resolve().is_relative_to(source.resolve()), 'leave the case unchanged')
            with output.open('xb') as f:
                f.write(result.read_bytes())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    with Session():
        exercise(args.source, args.out)
