"""Verify the stored shift, then locate the first split before or at the failed law."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from casecheck import evaluate
from objectinfo import require
from proof_profile import Session
from tool_reports import parse, same, publish
from verification.frontend import ROOT
from verification.harbor import read_case
from verification.harbor.sessions import encode


def run_cli(step, raw, spec, journal, out):
    with TemporaryDirectory() as work:
        d = Path(work)
        for name, value in [('port.aid', raw), ('model.json', spec), ('journal.json', journal)]:
            (d / name).write_bytes(value)
        cmd = [
            ROOT / 'aid',
            'cases',
            d / 'port.aid',
            '--proc',
            'operate',
            '--against',
            step,
            '--model',
            d / 'model.json',
            '--from-session',
            d / 'journal.json',
            '--watch',
            'law=inventory',
            '--session-format',
            'harbor.session',
            '--where',
            'fifo',
            '--where',
            'inventory',
            '--enabled-only',
            '--rust',
        ]
        report = d / 'trial.json'

        def call(expected, *args):
            result = subprocess.run([*cmd, *args], capture_output=True, timeout=60)
            require(result.returncode == expected and b'Traceback' not in result.stderr, 'wrong CLI result')
            if expected == 2:
                require(not result.stdout and result.stderr, 'bad refusal')
            else:
                require(not result.stderr, 'unexpected diagnostic')
            return result.stdout

        call(1, '-o', report)
        require(same(out, parse(report.read_bytes())), 'wrong CLI witness')
        again = parse(call(1, '--replay', report))
        require(again.pop('reproduced') and same(out, again), 'wrong CLI replay')
        broken = parse(journal)
        broken['history'][-1]['state']['head'] ^= 1
        (d / 'journal.json').write_bytes(encode(broken))
        call(2, '-o', d / 'rejected.json')
        require(not (d / 'rejected.json').exists(), 'produced a report from a forged journal')


def check(source, dest):
    files = read_case(source)
    raw = files['src/port.aid']
    spec = files['src/port.json']
    opts = dict(
        model=spec,
        watch=['law=inventory'],
        session_format='harbor.session',
        where=['fifo', 'inventory'],
        enabled_only=True,
        rust=True,
    )
    records = {}
    for mode, peer, n, first, field in (
        ('gap', 'gap', 6, 2, 'stamp'),
        ('blind', 'blind', 10, 10, 'head'),
        ('operate', 'blind', 22, 14, 'head'),
    ):
        archive = files[f'reports/session-{mode}.json']
        journal = parse(archive)
        r = evaluate(raw, 'operate', against=peer, session=archive, **opts)
        meta = r['session']
        require(
            r['status'] == 'difference' and r['checked'] == first and meta['first_split'] == first,
            'wrong split',
        )
        require(meta['history_verified'] and meta['steps'] == n and r['requested'] == n, 'unchecked frames')
        require(meta['side'] == ('left' if mode == 'operate' else 'right'), 'wrong source')
        require(meta['status'] == ('executed' if mode == 'operate' else 'violation'), 'wrong verdict')
        require(
            r['original']['session_step'] == first
            and r['original']['prefix']['codes'] == journal['commands'][: first - 1]
            and same(r['original']['prefix']['states'], [x['state'] for x in journal['history'][:first]]),
            'not the original trajectory',
        )
        require(
            r['difference']['path'] == ['objects', 's', field] and r['difference']['results'] == [0, 0],
            'wrong effect',
        )
        for side in ('original', 'reduced'):
            w = r[side]
            values = [w[impl]['objects']['s'][field] for impl in ('left', 'right')]
            require(values == ([1, 0] if field == 'stamp' else [2, 3]), 'lost the visible difference')
            require(w['prefix']['same_states'] and w['prefix']['enabled'], 'lost common reachability')
            print(
                'PASS',
                mode,
                n,
                'verified commands, split at',
                first,
                side,
                w['prefix']['codes'],
                'then',
                w['args'][1],
                field,
                values,
                'returns 0/0',
                flush=True,
            )
        require(r['reduced']['prefix']['depth'] == (1 if field == 'stamp' else 9), 'unexpected reduction')
        run_cli(peer, raw, spec, archive, r)
        print('PASS', mode, 'CLI, exact replay, rejection on forged final frame', flush=True)
        records[mode] = r
        rc = evaluate(raw, 'operate', against=peer, session=archive, observe='result', **opts)
        if mode == 'gap':
            require(
                rc['status'] == 'unknown' and rc['at'] == 3 and rc['cutoff'] == 'session_unreachable_state',
                'unreachable state treated as a sample',
            )
        else:
            require(rc['status'] == 'sampled' and rc['checked'] == n, 'wrong status-only comparison')
        require(rc['session']['first_split'] == first and not rc['proves_equivalence'], 'lost split')
        print('PASS', mode, 'status only', rc['status'], rc['checked'], rc.get('cutoff', ''), flush=True)
    normal = files['reports/session-operate.json']
    rows = evaluate(raw, 'operate', session=normal, **opts)
    require(
        rows['status'] == 'generated'
        and rows['checked'] == 22
        and [r['args'][1] for r in rows['cases']] == parse(normal)['commands'],
        'lost command order',
    )
    print('PASS 22 generated typed inputs including repeated visits', flush=True)
    if dest is not None:
        require(not dest.resolve().is_relative_to(source.resolve()), 'leave the case unchanged')
        dest.mkdir()
        for name, row in records.items():
            publish(row, dest / (name + '.json'))
        publish(rows, dest / 'inputs.json')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--out', type=Path, help='new directory for the three differences and typed inputs')
    args = parser.parse_args()
    with Session():
        check(args.source, args.out)
