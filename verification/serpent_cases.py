"""Reproduce the two-axis error in a local probe derived from the verified Serpent case."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from casecheck import evaluate
from objectinfo import require
from verification.frontend import ROOT
from verification.serpent import application, changed


def probe(source):
    start = source.index('fn radius(')
    radius = source[start : source.index('\n}', start) + 2]
    first = source.index('    delta[0] = ', source.index('internal proc hunt('))
    guard = source.index('    guard r2 <= ', first)
    expressions = source[first:guard].replace('s.room', 'room')
    require(
        expressions.count('delta[') == 2 and expressions.count('radius(') == 1, 'unexpected probe shape'
    )
    # Expose just the decision to pursue. The original actor motion, board
    # and UI have no part in this predicate. Keep the actual fold and data
    # flow at the call site and give both versions identical public types.
    return (
        radius
        + """
proc alarm(head:u32,enemy:u32,room:u32,delta:edit buffer<f32,2>)->u32
    uses[fp,read(delta),write(delta)] {
    guard head<384 else return 2;
    guard enemy<384 else return 2;
    guard head!=enemy else return 2;
"""
        + expressions
        + """
    guard r2 <= limitR * limitR else return 0;
    return 1;
}
"""
    ).encode()


def programs(root):
    source, controls = application(root)
    return probe(source), probe(changed(source, controls['wrong-delta']))


def inputs(root, seed, rust=False):
    a, b = programs(root)
    return evaluate(
        a,
        'alarm',
        reference=b,
        rust=rust,
        sums=['radius'],
        seed=seed,
        ranges={'head': (0, 384), 'enemy': (0, 384), 'room': (1, 2)},
        observe='result',
        count=512,
    )


def validate(case):
    head, enemy, room, _ = case['args']
    require(head != enemy and room == 1 and max(head, enemy) < 384, 'vacuous witness')
    dx = enemy % 24 - head % 24
    dy = enemy // 24 - head // 24
    exact = dx * dx + dy * dy
    wrong = 2 * dx * dx
    threshold = (5 + room) ** 2
    require(
        (case['left']['result'], case['right']['result'])
        == (int(exact <= threshold), int(wrong <= threshold)),
        'incorrect distance classifications',
    )
    for key, second in [('left', dy), ('right', dx)]:
        require(case[key]['objects']['delta'] == [dx, second], 'coordinate mismatch')
    return dict(cells=[head, enemy], expected=exact, actual=wrong, threshold=threshold)


def independent():
    # Compare a complete finite integer oracle with the two witnesses.
    # Minimality here is a property of this particular bounded experiment.
    first = {}
    misses = extra = pairs = 0
    for room in range(1, 6):
        threshold = (5 + room) ** 2
        for head in range(384):
            for enemy in range(384):
                if head == enemy:
                    continue
                pairs += 1
                dx = enemy % 24 - head % 24
                dy = enemy // 24 - head // 24
                expected = dx * dx + dy * dy <= threshold
                changed = 2 * dx * dx <= threshold
                misses += expected and not changed
                extra += changed and not expected
                if room == 1 and changed != expected:
                    first.setdefault('greater' if expected else 'less', [head, enemy])
    require((pairs, misses, extra) == (735360, 41292, 88988), 'unexpected reference counts')
    print(
        'PASS independent enumeration', pairs, 'pairs', misses, 'missed', extra, 'extra', first, flush=True
    )
    return first


def cli(folder, seed, expected):
    out = folder / f'{seed}.json'
    command = [
        sys.executable,
        '-B',
        ROOT / 'aid',
        'cases',
        folder / 'original.aid',
        '--proc',
        'alarm',
        '--reference',
        folder / 'reference.aid',
        '--range',
        'head=0..384',
        '--range',
        'enemy=0..384',
        '--range',
        'room=1..2',
        '--observe',
        'result',
        '--require-sumsq',
        'radius',
        '--seed',
        str(seed),
        '--count',
        '512',
        '--rust',
    ]
    for option in ('-o', '--replay'):
        p = subprocess.run([*command, option, out], capture_output=True, timeout=120)
        require(p.returncode == 1 and not p.stderr, f'case command failed {p.stderr[:100]!r}')
        value = json.loads(out.read_bytes() if option == '-o' else p.stdout)
        if option == '--replay':
            require(value.pop('reproduced') is True, 'missing replay')
        require(value == json.loads(json.dumps(expected)), 'changed CLI response')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--seeds', type=int, nargs='+', default=[0, 1])
    opts = parser.parse_args()
    a, b = programs(opts.source)
    print('Local probes', sha256(a).hexdigest(), sha256(b).hexdigest(), flush=True)
    classes = set()
    first = independent()
    with TemporaryDirectory() as work:
        folder = Path(work)
        (folder / 'original.aid').write_bytes(a)
        (folder / 'reference.aid').write_bytes(b)
        for seed in opts.seeds:
            report = inputs(opts.source, seed, rust=True)
            require(
                report['status'] == 'difference' and report['shrink']['status'] == 'local',
                'no locally reduced example',
            )
            cli(folder, seed, report)
            print(
                'PASS seed',
                seed,
                'case',
                report['checked'],
                'before',
                validate(report['original']),
                'after',
                validate(report['reduced']),
                report['shrink'],
                flush=True,
            )
            classes.add(report['difference']['order'])
            if opts.seeds == [0, 1]:
                require(
                    validate(report['reduced'])['cells'] == first[report['difference']['order']],
                    'default witnesses do not match lexicographic minima',
                )
            print(json.dumps(report, separators=(',', ':')))
    require(classes == {'less', 'greater'}, 'missing an error direction')


if __name__ == '__main__':
    main()
