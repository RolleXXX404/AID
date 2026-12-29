"""Independent strategy trials on the same first and last query, with mandatory replay."""

import argparse
from collections import Counter
import json
from pathlib import Path

from check import compile_source
from independence import attempt, policy, reconcile, relation, replay
from mutation_model import trace
from mutation_sites import digest
from objectinfo import require
from proof_reports import independent, prepare
from verification.frontend import ROOT
from verification.lumen import stats, output
from verification.onair import case
from verification.research.matrix.compiler import compile_matrix

CASES = ('one_tick', 'initial', 'zero', 'bad_full', 'column', 'miswire', 'reserve', 'transient')
FAIL = {'bad_full', 'miswire', 'transient'}
MODES = ('default', 'simplify')


def trials(source, opts, expected, rounds, original=None):
    mod, name, _ = prepare(source, opts['procedure'], opts['target'], True)
    rule = policy(mod.exports[name], opts['secret'], opts['local'])
    q = relation(mod, name, rule, 5000)
    records = {key: [] for key in MODES}
    exported = {}
    for i in range(rounds):
        answers = {}
        for mode in MODES if i % 2 == 0 else MODES[::-1]:
            saved = []
            reply = attempt(mod, name, opts, q, mode, 5000, saved.append)
            script = saved[0]
            require(exported.setdefault(mode, script) == script, 'query changed across trials')
            info = reply['relation']
            require(info['sha256'] == digest(script) and len(info['checks']) == 2, 'missing query record')
            require(info['checks'][0]['status'] == 'sat', 'admissible pair required')
            require(reply['status'] in (expected, 'UNKNOWN'), 'different answer or invalid witness')
            if mode == 'simplify':
                require(reply['status'] == expected, 'incomplete simplification proof')
            if reply['status'] == 'different':
                pair = reply['witness']
                require(
                    pair == replay(mod, name, opts['secret'], opts['local'], pair['inputs']),
                    'concrete replay drift',
                )
                if expected == 'different' and opts.get('events_only'):
                    require(pair['differences'] == ['events'], 'expected only a transient leak')
                info['differences'] = pair['differences']
            answers[mode] = reply
            records[mode].append(
                dict(answer=reply['status'], solver_ns=info['solver_ns'], checks=info['checks'])
            )
        require(
            reconcile(*[answers[m] for m in MODES])['status'] != 'conflict',
            'two conclusive answers disagree',
        )
    if original is not None:
        require(original == exported['default'], 'default formula differs from supplied input')
    head, suffix = exported['default'].rsplit('(check-sat)', 1)
    require(
        exported['simplify'] == head + '(check-sat-using (then simplify solve-eqs simplify qfbv))' + suffix,
        'more than the final command changed',
    )
    return {
        m: dict(
            sha256=digest(exported[m]),
            bytes=len(exported[m]),
            z3=answers[m]['relation']['z3'],
            counts=dict(Counter(x['answer'] for x in rows)),
            wall_ns=stats([x['solver_ns'] for x in rows]),
            samples=rows,
        )
        for m, rows in records.items()
    }


def known_pair(read):
    values = json.loads(read('reports/witness.json'))['inputs']
    for label, expected in [('initial', [8388608, 8388608]), ('bad_full', [8388608, 10485760])]:
        module = compile_source(read(f'reports/pairs/{label}.aid'))
        seen = [trace(module, 'projected', args, store_values=True)['objects']['air'][0] for args in values]
        require(seen == expected, 'unexpected output for the original witness')
    print('PASS supplied concrete pair: 8388608 twice, miswire gives 8388608 and 10485760', flush=True)


def matrix(read):
    src = read('aid/bus.matrix')
    words = [3, 7, 11, 15]
    mute = 'gain[15]==0'
    domain = 'pcm<=65535'
    plans = [
        ('bus', src, [mute, domain], 'independent'),
        ('no-mute', src, [domain], 'different'),
        ('unrestricted-pcm', src, [mute], 'different'),
        ('wrong-gain', src.replace('gain[s,d]', '(gain[s,d] + 1)'), [mute, domain], 'different'),
    ]
    result = {}
    for name, text, bounds, want in plans:
        report = independent(
            text,
            secret=['pcm[3,7,11,15]'],
            public_words=['wide[3,7,11,15]'],
            matrix=True,
            assume=bounds,
            strategy='simplify',
        )
        require(report['status'] == want, f'{name}: {report.get("reason")}')
        item = result[name] = dict(
            source_sha256=report['source_sha256'],
            status=report['status'],
            assumptions=bounds,
            relation=report['relation'],
        )
        if want == 'different':
            witness = report['witness']
            a, b = witness['inputs']
            require(
                a[1:] == b[1:]
                and a[0] != b[0]
                and all(x == y or i in words for i, (x, y) in enumerate(zip(a[0], b[0], strict=True))),
                'public input drift',
            )
            program = compile_matrix(text, schedule='tile', strict=True)
            spec = program.spec
            for inputs, out in zip(witness['inputs'], witness['traces'], strict=True):
                status, outputs = spec.evaluate(dict(zip(spec.law.views, inputs, strict=True)))
                require((out['result'], out['objects']) == (status, outputs), 'matrix oracle drift')
            x, y = witness['visible']
            if name == 'unrestricted-pcm':
                require(x['result'] != y['result'], 'missing status leak')
            else:
                require(x['objects']['wide'] != y['objects']['wide'], 'missed public word leak')
            item['differences'] = witness['differences']
        print('PASS original layout', name, want, flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('onair', type=Path)
    parser.add_argument('--json', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=5)
    args = parser.parse_args()
    require(args.rounds >= 1, 'need positive rounds')
    output(args.json, args.onair)
    read = case(args.onair)
    known_pair(read)
    results = dict(matrix=matrix(read), timeout_ms=5000, queries=2, cases={})
    for key in (*CASES, 'pair', 'route'):
        if key in CASES:
            base = f'reports/pairs/{key}'
            src = read(base + '.aid')
            original = read(base + '.smt2')
            opts = json.loads(read(base + '.json'))
            require(
                opts['source_sha256'] == digest(src) and opts['relation']['sha256'] == digest(original),
                'unverified input',
            )
            opts['events_only'] = key == 'transient'
        else:
            src = (ROOT / 'verification/lumen/pair.aid').read_text('ascii')
            if key == 'route':
                src = src.replace('cmd.x = cast[1]', 'cmd.x = priv[1]')
            opts = dict(procedure='compose', secret=['priv'], local=['local'], target='aarch64')
            original = None
        opts.update(public=[], assumptions=[])
        expect = 'different' if key in FAIL or key == 'route' else 'independent'
        info = results['cases'][key] = trials(src, opts, expect, args.rounds, original)
        print(
            f'PASS {key} {info["default"]["counts"]} vs {info["simplify"]["counts"]}, medians ns {info["default"]["wall_ns"]["median"]} and {info["simplify"]["wall_ns"]["median"]}',
            flush=True,
        )
    with args.json.open('x') as out:
        json.dump(results, out, indent=2, sort_keys=True)
        out.write('\n')


if __name__ == '__main__':
    main()
