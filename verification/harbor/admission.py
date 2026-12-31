"""Replay the two inadmissible Harbor reductions and the filtered witnesses."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from casecheck import evaluate
from check import compile_source
from model import run
from objectinfo import require
from proof_profile import Session
from tool_reports import parse, same
from verification.frontend import ROOT
from verification.harbor import read_case


def compare(folder):
    files = read_case(folder)
    source = files['src/port.aid']
    spec = parse(files['src/port.json'])
    report = parse(files['reports/blind.json'])
    prior = report['trace']['states'][-2]
    action = spec['actions'][report['trace']['actions'][-1]]
    require(
        action == 8 and prior['left'] == prior['amber'] == 1 and prior['head'] == prior['tail'] == 2,
        'wrong state',
    )
    sample = [prior, action]
    module = compile_source(source.decode())
    bounds = {'s.' + k: v for k, v in spec['fields'].items()}
    bounds['code'] = [1, 13]
    laws = ('fifo', 'inventory')

    def check(s):
        return tuple(run(module, name, [s])['result'] for name in laws)

    require(check(prior) == (0, 0), 'test input must be admissible')
    for labels, domain, want in [
        ((), {}, (4, 0)),
        ((), bounds, (0, 2)),
        (('fifo',), {}, (0, 2)),
        (('inventory',), {}, (4, 0)),
        (laws, {}, (0, 0)),
        (laws, bounds, (0, 0)),
        (laws[::-1], {}, (0, 0)),
    ]:
        r = evaluate(
            source, 'operate', against='blind', args=sample, count=1, where=labels, ranges=domain, rust=True
        )
        if not labels:
            saved = 'ranges' if domain else 'effects'
            require(same(r, parse(files['reports/' + saved + '.json'])), 'default report changed')
        rec, op = r['reduced']['args']
        require(
            op == action
            and check(rec) == want
            and r['difference']['path'] == ['objects', 's', 'head']
            and r['difference']['results'] == [0, 0],
            'different witness',
        )
        require(r['shrink']['status'] == 'local', 'unfinished reduction')
        if want == (0, 0):
            require(
                rec == prior
                and [r['reduced'][side]['objects']['s']['head'] for side in ('left', 'right')] == [2, 3],
                'lost stale receipt',
            )
        print(
            'PASS',
            labels,
            'ranges',
            len(domain),
            'laws',
            want,
            'attempts',
            r['shrink']['attempts'],
            'refusals',
            [p['rejected_shrinks'] for p in r.get('where', [])],
            flush=True,
        )

    only = evaluate(source, 'operate', against='blind', observe='result', args=sample, count=1, rust=True)
    require(
        same(only, parse(files['reports/codes.json'])) and only['status'] == 'sampled',
        'status-only control',
    )
    generated = evaluate(
        source, 'operate', count=32, seed=71, where=laws, ranges=bounds, rust=True, max_draws=10000
    )
    require(
        generated['status'] == 'generated'
        and all(check(row['args'][0]) == (0, 0) for row in generated['cases']),
        'invalid generated data',
    )
    print(
        'PASS generation',
        generated['checked'],
        'accepted of',
        generated['drawn'],
        generated['where'],
        flush=True,
    )
    with TemporaryDirectory() as work:
        d = Path(work)
        path = d / 'source.aid'
        path.write_bytes(source)
        name = d / 'filtered.json'
        cmd = [
            ROOT / 'aid',
            'cases',
            path,
            '--proc',
            'operate',
            '--against',
            'blind',
            '--where',
            'fifo',
            '--where',
            'inventory',
            '--rust',
            '--args',
            json.dumps(sample),
        ]

        def call(flag, rc):
            result = subprocess.run([*cmd, flag, name], capture_output=True, timeout=60)
            require(
                result.returncode == rc and (not result.stderr if rc == 1 else not result.stdout),
                'unexpected report result',
            )
            return result

        call('-o', 1)
        replayed = parse(call('--replay', 1).stdout)
        require(replayed.pop('reproduced') and same(replayed, parse(name.read_bytes())), 'replay mismatch')
        replayed['reduced']['args'][0]['amber'] = 0
        name.write_text(json.dumps(replayed))
        call('--replay', 2)
        print('PASS CLI exact replay, tampered final stock rejected')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    with Session():
        compare(parser.parse_args().source)
