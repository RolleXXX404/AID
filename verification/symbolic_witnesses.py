"""Reproduce the 12 ambiguous symbolic failures of the frozen system corpus."""

import inspect
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from objectinfo import require
from postcheck import word
import solver_bridge
from verification.frontend import RUST
from verification.local_control import extract

BASE = '45cc57969b35bde78bff498a79df770a708642c5'
# Positions refer to cases() from BASE, regardless of later corpus changes.
POSITIONS = (2505, 2510, 2515, 2520, 2525, 2530, 2535, 2540, 2575, 2593, 2745, 2865)


def capture(source, width):
    """Observe actual SAT models without modifying any query or reply."""
    from unittest.mock import patch
    from check import compile_source
    from postcheck import group_claims
    from syntax import AidError
    import solver_bridge

    original = solver_bridge._check
    snapshots = []

    def observe(program, indices, names, **kwargs):
        response = original(program, indices, names, **kwargs)
        if response is not None and response[1] is not None:
            index, values = response
            windows = kwargs.get('windows')
            member = windows[index][0] if windows else index
            if values.get(f'member{member}') == 1:
                snapshots.append((program, member, values))
        return response

    with patch.object(solver_bridge, '_check', observe), group_claims(width):
        try:
            compile_source(source)
        except AidError as ex:
            if ex.code != 'E72':
                raise
            program, member, values = snapshots[-1]
            details = ex.counterexample
            if details['family']['index'] != values['ordinal']:
                raise ValueError('diagnostic differs from solver model')
            return dict(program=program, member=member, values=values, details=details)
    raise ValueError('missing failure')


def prior():
    # Keep the old checker, corpus, and its own C adapter in a separate process.
    worker = (
        """import json,sys
sys.path.insert(0,sys.argv[1])
from verification.system_contracts import cases
"""
        + inspect.getsource(capture)
        + """
selected=set(json.loads(sys.argv[2]))
for i,(source,expected) in enumerate(cases(),1):
    if i in selected:
        if expected!='E72':raise ValueError('unexpected historical case')
        print(json.dumps([i,source,capture(source,1),capture(source,8)]))
"""
    )
    with TemporaryDirectory(prefix='aid-ordinal-control-') as name:
        extract(name, BASE)
        raw = subprocess.check_output(
            [sys.executable, '-I', '-B', '-c', worker, name, json.dumps(POSITIONS)], cwd=name, timeout=300
        )
    rows = [json.loads(line) for line in raw.splitlines()]
    require(tuple(row[0] for row in rows) == POSITIONS, 'different historical corpus')
    return rows


def pin(program, member, values):
    # Hold *all* exposed words fixed, including the input, ordinal, selected
    # family bit, returned value, definedness, coverage, and failure site.
    widths = {m[1] or m[2]: int(m[3] or 1) for m in solver_bridge._WORD.finditer(program)}
    terms = ''.join(f'(assert (= {key} {word(value, widths[key])}))\n' for key, value in values.items())
    confirmed = solver_bridge.replay_claim(program + terms, member, list(values))
    require(confirmed == (member, values), 'pinned witness did not reproduce the violation')


def rust(source, width, env):
    run = subprocess.run(
        [RUST, 'raw', '-', '--diagnostic-format=json', f'--group-claims={width}'],
        input=source.encode(),
        env=env,
        capture_output=True,
        timeout=90,
    )
    require(run.returncode == 1 and not run.stdout, 'expected a rejection')
    err = json.loads(run.stderr)
    require(err['code'] == 'E72', 'unexpected Rust rejection')
    return err['counterexample']


def main():
    with TemporaryDirectory() as name:
        (Path(name) / 'python3').symlink_to(sys.executable)
        fallback = dict(os.environ, PATH=name)
        for i, source, left, right in prior():
            a, b = (capture(source, g) for g in (1, 8))
            for record in (left, right, a, b):
                require(
                    (record['program'], record['member']) == (a['program'], a['member']),
                    'changed claim or definitions',
                )
            require(a['details'] == b['details'], 'unstable Python witness')
            for item in (left, right, a):
                pin(a['program'], a['member'], item['values'])
            indices = []
            for env in (None, fallback):
                first, second = (rust(source, g, env) for g in (1, 8))
                require(first == second, 'unstable Rust witness')
                require(
                    first['condition'] == a['details']['condition']
                    and first['family']['binder'] == a['details']['family']['binder']
                    and first['cause'] == a['details']['cause'],
                    'different failing obligation',
                )
                indices.append(first['family']['index'])
            print(
                f'PASS case {i}, condition {a["details"]["condition"]}, '
                f'old {left["values"]["ordinal"]} / {right["values"]["ordinal"]}, '
                f'Python {a["values"]["ordinal"]}, Rust CLI {indices[0]}, Rust adapter {indices[1]}',
                flush=True,
            )
    print('PASS 36 pinned SAT models, matching width 1 and 8 within each current frontend and backend')


if __name__ == '__main__':
    main()
