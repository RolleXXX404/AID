"""Replay the three browser downloads and reduce longer, independently replayed sessions."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from finite_session import evaluate
from objectinfo import require
from proof_profile import Session
from tool_reports import parse, same
from verification.frontend import ROOT
from verification.harbor import read_case


def encode(data):
    return json.dumps(data, ensure_ascii=False, separators=(',', ':')).encode()


def exercise(source, output):
    files = read_case(source)
    raw = files['src/port.aid']
    spec = files['src/port.json']
    labels = parse(spec)['actions']
    opts = dict(watch=['law=inventory'], session_format='harbor.session', rust=True)
    records = {}
    with TemporaryDirectory() as work:
        d = Path(work)
        for step, law, steps in [('operate', 0, 22), ('gap', 1, 6), ('blind', 2, 10)]:
            data = files[f'reports/session-{step}.json']
            saved = parse(data)
            commands = saved['commands']
            require(len(commands) == steps, 'different exported session')

            def cli(rc, *args):
                p = subprocess.run(
                    [
                        ROOT / 'aid',
                        'model',
                        source / 'src/port.aid',
                        '--spec',
                        source / 'src/port.json',
                        '--step',
                        step,
                        '--rust',
                        '--watch',
                        'law=inventory',
                        *args,
                    ],
                    capture_output=True,
                    timeout=90,
                )
                require(
                    p.returncode == rc
                    and b'Traceback' not in p.stderr
                    and (not p.stdout and p.stderr if rc == 2 else not p.stderr),
                    f'wrong process response {step} {p.returncode} {p.stderr[:120]}',
                )
                return p.stdout

            report = d / f'{step}.json'
            flags = [
                '--session-format',
                opts['session_format'],
                '--session',
                source / f'reports/session-{step}.json',
            ]
            rc = int(law != 0)
            cli(rc, *flags, '-o', report)
            row = parse(report.read_bytes())
            repeated = parse(cli(rc, *flags, '--replay', report))
            require(repeated.pop('reproduced') and same(row, repeated), 'different replay')
            require(
                row['history_verified']
                and not row['spec_hash_supplied']
                and row['steps'] == steps
                and row['original']['history'][-1]['law'] == law,
                'wrong verified history',
            )
            if not law:
                require(row['status'] == 'executed' and row['can_stop'], 'did not finish')
            else:
                require(
                    row['status'] == 'violation'
                    and row['failure'] == dict(kind='invariant', label=f'inventory={law}'),
                    'missing violation',
                )
            print(
                'PASS',
                step,
                steps,
                'commands',
                len(saved['history']),
                'frames',
                row['status'],
                law,
                flush=True,
            )
            plain = {**saved, 'position': 0}
            test = evaluate(raw, spec, step=step, session=encode(plain), **opts)
            require(
                test['history_verified'] and test['steps'] == steps and test['position'] == 0,
                'lost the suffix',
            )
            for i in range(len(plain['history'])):
                for key in ('state', 'code', 'law'):
                    broken = deepcopy(plain)
                    cell = broken['history'][i]
                    if key == 'state':
                        cell['state']['head'] ^= 1
                    else:
                        cell[key] ^= 1
                    try:
                        evaluate(
                            raw,
                            spec,
                            step=step,
                            session=encode(broken),
                            watch=opts['watch'],
                            session_format=opts['session_format'],
                        )
                    except ValueError as ex:
                        require(f'differs at frame {i}' in str(ex), 'wrong frame')
                    else:
                        raise ValueError(f'accepted corrupt {key} {i}')
            print(
                'PASS',
                step,
                3 * (steps + 1),
                'single-field corruptions refused even with position zero',
                flush=True,
            )
            changed = d / 'tampered.json'
            broken = deepcopy(plain)
            broken['history'][-1]['state']['paid'] = False
            changed.write_bytes(encode(broken))
            cli(2, '--session-format', 'harbor.session', '--session', changed)
            if law:
                longer = [labels['powerOff'], labels['boot']] * 16 + commands
                reduced = d / f'{step}-canonical.json'
                opts2 = ['--commands', json.dumps(longer), '--shrink', '256']
                run = parse(cli(1, *opts2, '--session-out', reduced))
                require(
                    run['failure'] == row['failure']
                    and run['original']['commands'] == longer
                    and run['reduced']['commands'] == commands
                    and run['shrink']['status'] == 'local',
                    'did not recover the shortest example',
                )
                canonical = parse(cli(1, '--session', reduced))
                require(
                    canonical['history_verified']
                    and canonical['spec_hash_supplied']
                    and same(canonical['original'], row['original']),
                    'changed reduced witness',
                )
                budget = evaluate(raw, spec, step=step, commands=longer, watch=opts['watch'], shrink=1)
                require(
                    budget['status'] == 'violation' and budget['shrink']['status'] == 'unknown',
                    'false minimum',
                )
                print(
                    'PASS',
                    step,
                    len(longer),
                    'to',
                    steps,
                    'steps',
                    run['shrink'],
                    'replayed',
                    run['reduced']['commands'],
                    'one attempt unknown',
                    flush=True,
                )
                records[reduced.name] = reduced.read_bytes()
            records[report.name] = report.read_bytes()
        if output:
            require(not output.resolve().is_relative_to(source.resolve()), 'leave the case unchanged')
            output.mkdir()
            for name, data in records.items():
                (output / name).write_bytes(data)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    with Session():
        exercise(args.source, args.out)
