"""Check whether an old acknowledgement can retire a different, already loaded ticket."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare as compare_abi
from aidllvm import TARGETS, emit_bundle
from casecheck import evaluate as compare_inputs
from check import compile_source, compile_with_proofs
from finite_check import evaluate as search
from finite_session import evaluate as play
from model import run
from objectinfo import require
from postcheck import group_claims
from proof_profile import Session
from syntax import AidError
from tool_reports import parse, same, publish
from verification.frontend import ROOT, OUT, checked_ir
from verification.harbor import read_case
from verification.harbor.intervals import change
from verification.rust_frontend import Corpus

# This projection is an explicit requirement, independent of the transition body.
FIELDS = ('head', 'tail', 'phase', 'stamp', 'left', 'right', 'amber', 'mint', 'blue')
DEFAULT = 'result <= 1, result != 0 => unwritten(s)'
PATH = [1, 2, 3, 4, 6, 2, 3, 4, 5, 2, 3, 8]


def rules(private):
    clauses = []
    for op, side in [('ReturnL', 'left'), ('ReturnR', 'right')]:
        prefix = 'policy != BLIND && ' if private else ''
        premise = prefix + f'result == 0 && code == code(Op.{op}) && old(s.{side}) != old(s.head)'
        effect = ' && '.join(
            f's.{key} == old(s.{key})' if key != side else f's.{key} == 0' for key in FIELDS
        )
        clauses.append(f'{premise} => {effect}')
    prefix = 'policy != GAP && ' if private else ''
    clauses.append(prefix + 'result == 0 && code == code(Op.Lift) => s.stamp == old(s.head)')
    return clauses


def extend(source, name, clauses):
    start = source.index('proc ' + name + '(')
    stop = source.index('] {', start)
    head = change(source[start:stop], DEFAULT, DEFAULT + ',\n        ' + ',\n        '.join(clauses))
    return source[:start] + head + source[stop:]


def strengthened(source):
    text = extend(source, 'transition', rules(True))
    public = rules(False)
    text = extend(text, 'operate', public)
    text = extend(text, 'blind', public[2:])
    return extend(text, 'gap', public[:2])


def policies(source):
    ordinary = 'return transition(&mut s, code, SAFE);'
    payload = 'if s.stamp == s.head { return transition(&mut s, code, BLIND); }\n    ' + ordinary
    return {
        'blind': change(source, ordinary, ordinary.replace('SAFE', 'BLIND')),
        'gap': change(source, ordinary, ordinary.replace('SAFE', 'GAP')),
        'premature': change(source, ordinary, payload),
    }


def check_contracts(original, strong):
    plain, checked = policies(original), policies(strong)
    for group in (1, 8):
        batch = Corpus()
        with group_claims(group):
            for source, count in [(original, 27), (strong, 36)]:
                _, ps = compile_with_proofs(source)
                require(sum(p.conditions for p in ps) == count, 'lost a postcondition')
                print(
                    'PASS group',
                    group,
                    count,
                    'claims',
                    sum(len(p.query) for p in ps),
                    'SMT bytes',
                    sum(p.query.count('(check-sat') for p in ps),
                    'queries',
                    flush=True,
                )
                batch.record(source)
            for name in plain:
                # Apply the same body edit to the two contract sets.
                batch.record(plain[name])
                try:
                    batch.record(checked[name])
                except AidError as ex:
                    c = ex.counterexample
                    require(
                        ex.code == 'E72' and c and c['cause'] == 'false' and c.get('modular'),
                        f'unexpected refusal {ex}',
                    )
                    print(
                        'PASS group',
                        group,
                        name,
                        'old contract accepted, stronger E72 in a modular model, condition',
                        c['condition'],
                        flush=True,
                    )
                else:
                    raise ValueError('missing refusal for a modified policy')
        for profile in ('debug', 'release'):
            batch.compare(OUT / profile / 'examples/check_corpus', group_size=group)
    for target in TARGETS:
        left = compile_source(original, target)
        right = compile_source(strong, target)
        compare_abi(right, interface(left))
        a = checked_ir(original, left, True)
        b = checked_ir(strong, right, True)
        require(a == b, 'postconditions changed executable IR')
        for level in range(4):
            require(
                emit_bundle(a, target, level, no_builtins=True)
                == emit_bundle(b, target, level, no_builtins=True),
                'postconditions changed the output',
            )
        print('PASS', target, 'logical ABI and identical IR, assembly and object O0-O3', flush=True)


def from_graph(report):
    graph = report['graph']
    states = graph['states']

    def key(i):
        return tuple(states[i][k] for k in FIELDS)

    return set(map(key, range(len(states)))), {
        (key(e['source']), e['action']): key(e['target']) for e in graph['edges']
    }


def assess(module, original, changed):
    vertices, links = from_graph(original)
    other, alternative = from_graph(changed)
    require(vertices == other and links.keys() == alternative.keys(), 'changed states or enabled commands')
    require(
        sum(v != alternative[k] for k, v in links.items()) == 112, 'wrong number of relabelled transitions'
    )
    counts = Counter()
    names = {code: token.s for token, code in module.domains['Op'].variants}
    require(set(original['actions'].values()) == names.keys(), 'different command alphabet')
    for (state, label), after in links.items():
        a = dict(zip(FIELDS, state, strict=True))
        op = original['actions'][label]
        for name in ('blind', 'gap', 'premature'):
            out = run(module, name, [a, op])
            require(out['result'] == 0, 'enabled command rejected')
            b = out['objects']['s']
            target = tuple(b[k] for k in FIELDS)
            if name == 'premature':
                require(target == alternative[state, label], 'changed graph not reproducible')
            if target == after:
                continue
            laws = [run(module, k, [b])['result'] for k in ('inventory', 'fifo', 'possible')]
            laws.extend(run(module, k, [a, op, b])['result'] for k in ('conservation', 'progress'))
            new = [run(module, k, [a, op, b])['result'] for k in ('reply_identity', 'lift_recorded')]
            require(new == ([0, 1] if name == 'gap' else [3, 0]), 'new rule missed a difference')
            require(laws in ([0] * 5, [2, 0, 0, 0, 0]), 'unexpected existing failure')
            counts[name, names[op], not any(laws), target in vertices] += 1
    expected = {('gap', 'Lift', True, False): 20}
    for side in ('ReturnL', 'ReturnR'):
        expected['blind', side, True, True] = 56
        expected['blind', side, False, False] = 20
        expected['premature', side, True, True] = 56
    require(counts == expected, 'unexpected changed transitions')
    for key, count in sorted(counts.items()):
        print(
            'PASS',
            *key[:2],
            'all original laws',
            key[2],
            'destination reachable',
            key[3],
            count,
            flush=True,
        )


def replay(raw, manifest, baseline, guarded, dest):
    # The counterexample of a modular proof need not be reachable.
    # Prove reachability separately by executing a concrete shared history.
    records = {}
    for step in ('operate', 'premature'):
        for label, spec in [('old', manifest), ('guarded', guarded)]:
            data = play(raw, spec, step=step, commands=PATH, watch=['stock=inventory'], rust=True)
            faulty = step == 'premature' and label == 'guarded'
            require(data['status'] == ('violation' if faulty else 'executed'), 'wrong session result')
            if faulty:
                require(data['failure'] == {'kind': 'edge', 'label': 'reply_identity=3'}, 'wrong edge')
            journal = data['original']
            require(all(row['stock'] == 0 for row in journal['history']), 'warehouse detected this trace')
            records[step, label] = journal
            if label == 'guarded':
                publish(journal, dest / f'{step}.json')
    for step in ('operate', 'premature'):
        require(
            same(records[step, 'old']['history'], records[step, 'guarded']['history']),
            'a law changed behavior',
        )
    good, bad = records['operate', 'guarded']['history'], records['premature', 'guarded']['history']
    require(same(good[:-1], bad[:-1]), 'state split before the stale reply')
    require([good[-1]['state']['head'], bad[-1]['state']['head']] == [2, 3], 'wrong outcomes')
    require(good[-2]['state']['left'] == 1 and good[-2]['state']['mint'] == 1, 'different cause')
    print(
        'PASS 12 commands',
        PATH,
        'common first 11 states after commands, stale return, stock 0/0',
        flush=True,
    )
    for title, frame in [('prior', good[-2]), ('operate', good[-1]), ('premature', bad[-1])]:
        print(title, frame['state'], flush=True)
    alt = baseline['graph']
    require(bad[-1]['state'] in alt['states'], 'expected a reachable target')
    journal = (dest / 'premature.json').read_bytes()
    options = dict(
        model=guarded,
        session=journal,
        watch=['stock=inventory'],
        rust=True,
        enabled_only=True,
        where=['inventory', 'fifo', 'possible'],
        against='premature',
    )
    different = compare_inputs(raw, 'operate', **options)
    require(
        different['status'] == 'difference'
        and different['checked'] == 12
        and different['difference']['results'] == [0, 0]
        and different['difference']['path'] == ['objects', 's', 'head'],
        'failed to distinguish equal result codes',
    )
    for key in ('original', 'reduced'):
        w = different[key]
        require(
            w['prefix']['same_states'] and w['prefix']['codes'] + [w['args'][1]] == PATH,
            'lost the common shortest trajectory',
        )
    publish(different, dest / 'witness.json')
    cmd = [
        ROOT / 'aid',
        'cases',
        dest / 'monitored.aid',
        '--proc',
        'operate',
        '--against',
        'premature',
        '--rust',
        '--model',
        dest / 'guarded.json',
        '--from-session',
        dest / 'premature.json',
        '--watch',
        'stock=inventory',
        '--where',
        'inventory',
        '--where',
        'fifo',
        '--where',
        'possible',
        '--enabled-only',
        '--replay',
        dest / 'witness.json',
    ]
    p = subprocess.run(cmd, capture_output=True, timeout=90)
    require(p.returncode == 1 and not p.stderr, 'replay did not report the expected difference')
    repeated = parse(p.stdout)
    require(repeated.pop('reproduced') and same(different, repeated), 'stale CLI witness')
    print('PASS exact CLI replay with 3 predicates and reachable input reduction', flush=True)


def audit(source, dest):
    files = read_case(source)
    raw = files['src/port.aid']
    original = raw.decode()
    require(
        tuple(f.name.s for f in compile_source(original).records['Pier'].fields) == FIELDS,
        'review the fields of the reply requirement',
    )
    strong = strengthened(original)
    sample = (ROOT / 'docs/harbor-contracts.md').read_text(encoding='utf-8')
    clause = sample.split('```aid\n', 1)[1].split('```', 1)[0]
    require(clause.split() == rules(False)[0].split(), 'documented reply clause changed')
    check_contracts(original, strong)
    # Keep the negative control and model observers separate from the
    # zero-cost proof-only comparison.
    monitored = raw + b'\n' + Path(__file__).with_suffix('.aid').read_bytes()
    spec = files['src/port.json']
    data = parse(spec)
    data['edges'] += ['reply_identity', 'lift_recorded']
    stronger = (json.dumps(data, ensure_ascii=False, indent=2) + '\n').encode()
    closed = {}
    for step, ruleset in [('operate', spec), ('premature', spec), ('operate', stronger)]:
        r = search(monitored, ruleset, step=step, policy='pilot', graph=True, rust=True)
        require(
            r['status'] == 'closed'
            and r['policy']['status'] == 'terminates'
            and (
                r['states'],
                r['transitions'],
                r['depth'],
                r['attempts'],
                r['queue_peak'],
                r['policy']['max_steps'],
            )
            == (319, 1028, 23, 3828, 33, 15),
            'unexpected graph',
        )
        key = 'protected' if ruleset == stronger else step
        closed[key] = r
        print(
            'PASS',
            key,
            'closed',
            r['states'],
            r['transitions'],
            r['depth'],
            r['attempts'],
            r['queue_peak'],
            'pilot',
            r['policy']['histogram'],
            flush=True,
        )
    require(same(closed['protected']['graph'], closed['operate']['graph']), 'new observers changed graph')
    assess(compile_source(monitored.decode()), closed['operate'], closed['premature'])
    for step, depth, label in [
        ('gap', 2, 'lift_recorded=1'),
        ('blind', 10, 'reply_identity=3'),
        ('premature', 12, 'reply_identity=3'),
    ]:
        failure = search(monitored, stronger, step=step, rust=True)
        require(
            failure['status'] == 'violation'
            and failure['depth'] == depth
            and failure['trace']['failure'] == dict(kind='edge', label=label),
            'different first violation',
        )
        commands = [failure['actions'][name] for name in failure['trace']['actions']]
        require(step != 'premature' or commands == PATH, 'different stale ticket witness')
        print(
            'PASS',
            step,
            label,
            'depth',
            depth,
            commands,
            'states',
            failure['states'],
            'attempts',
            failure['attempts'],
            'queue peak',
            failure['queue_peak'],
            flush=True,
        )
    cut = search(monitored, stronger, step='premature', overrides={'depth': 11}, rust=True)
    require(cut['status'] == 'unknown' and not cut.get('trace'), 'depth cut certified a model')
    print('PASS lower depth 11 unknown', flush=True)
    require(not dest.resolve().is_relative_to(source.resolve()), 'leave the case unchanged')
    dest.mkdir()
    for name, payload in [
        ('contract.aid', strong.encode()),
        ('monitored.aid', monitored),
        ('old.json', spec),
        ('guarded.json', stronger),
    ]:
        (dest / name).write_bytes(payload)
    replay(monitored, spec, closed['operate'], stronger, dest)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument(
        '--out', type=Path, help='new private directory for the two variants and verified traces'
    )
    args = parser.parse_args()
    with TemporaryDirectory() as work, Session():
        audit(args.source, args.out if args.out else Path(work) / 'records')
