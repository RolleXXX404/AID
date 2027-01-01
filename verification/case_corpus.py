"""Differential data generation over public AID examples and reproducible shrink controls."""

from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from aidguide import render
from casecheck import evaluate
from check import compile_source
from model import run
from objectinfo import require
from proof_profile import Session
from tool_reports import same
from verification.frontend import ROOT, example_source

NAMES = (
    'completion',
    'wire/msg_info',
    'contracts/relay',
    'contracts/fanout',
    'systems/retry',
    'systems/flags',
    'systems/short_circuit',
    'systems/values',
    'systems/modules',
    'systems/when',
    'systems/address',
    'systems/slices',
    'systems/workspace',
    'systems/edit_blocks',
    'systems/blocks',
    'systems/ownership',
    'arithmetic/signed',
    'arithmetic/floating',
    'arithmetic/division',
    'models/rewind',
)


def corpus():
    counts = Counter()
    for name in NAMES:
        src = example_source(ROOT / 'examples' / (name + '.aid'))
        with Session():
            module = compile_source(src)
            for key, proc in module.exports.items():
                if not module.visible(key):
                    continue
                public = module.source_name(key)
                report = evaluate(src.encode(), public, seed=529, count=16, rust=True)
                require(
                    report['status'] == 'generated' and report['checked'] == 16,
                    f'missing cases {name}/{public}',
                )
                require(not report['proves_equivalence'], 'incorrect proof claim')
                counts['procedures'] += 1
                for item in report['cases']:
                    actual = run(module, key, item['args'], store_values=True)
                    require(
                        all(same(v, item['output'][field]) for field, v in actual.items()),
                        f'replay failed {public}',
                    )
                    counts['cases'] += 1
                    counts['observations'] += len(item['output']['acquire_order'])
                    counts['actions'] += len(item['output']['actions'])
                    counts['events'] += len(actual['events'])
        print('PASS', name, 'Python execution and Rust IR, cumulative', dict(counts), flush=True)
    require(min(counts['actions'], counts['observations']) > 0, 'missing protocol cases')


def truth_tables():
    rows = 0
    for width in range(1, 11):
        names = [f'f{i}' for i in range(width)]
        params = ','.join(f'{name}:bool' for name in names)
        expr = names[0]
        for flag in names[1:]:
            expr = f'({expr} != {flag})'
        src = f'proc odd({params})->bool uses[]{{return {expr};}}'.encode()
        table = evaluate(src, 'odd', truth_table=True, rust=True)
        require(table['status'] == 'generated' and table['truth_table']['complete'], 'incomplete domain')
        require(table['checked'] == len(table['cases']) == 1 << width, 'wrong number of rows')
        for number, item in enumerate(table['cases']):
            bits = [x == '1' for x in f'{number:0{width}b}']
            require(same(item['args'], bits), 'noncanonical bit or order')
            require(item['output']['result'] is bool(number.bit_count() & 1), 'incorrect parity')
            rows += 1
    src = render(['truth', '--example']).encode()
    result = evaluate(src, 'both', against='first', truth_table=True, rust=True)
    require(result['status'] == 'difference' and same(result['reduced']['args'], [True, False]),
            'missed a row in the guide example')
    print(f'PASS truth tables: {rows} rows, 1..10 flags and the guide counterexample', flush=True)


def exercise():
    with TemporaryDirectory() as work:
        d = Path(work)
        before = d / 'a.aid'
        other = d / 'b.aid'
        text = render(['cases', '--example'])
        before.write_text(text, encoding='utf-8')
        other.write_text(text.replace('n < 5', 'n < 8'), encoding='utf-8')
        for label, flags, expected in [
            ('example', ['--against', 'wide', '--range', 'n=0..8'], 1),
            ('two sources', ['--reference', other, '--range', 'n=0..8'], 1),
            ('input', ['--against', 'wide', '--args', '[7]'], 1),
            ('sample', ['--against', 'wide', '--range', 'n=0..5'], 0),
            ('cut', ['--against', 'wide', '--max-words', '1'], 3),
            ('reduction budget', ['--against', 'wide', '--args', '[7]', '--max-shrinks', '1'], 1),
        ]:
            cmd = [ROOT / 'aid', 'cases', before, '--proc', 'small', '--rust', *flags]
            out = d / (label + '.json')
            for opt in ('-o', '--replay'):
                p = subprocess.run([*cmd, opt, out], capture_output=True, timeout=60)
                require(p.returncode == expected and not p.stderr, 'unexpected CLI response')
                if opt == '-o':
                    require(not p.stdout, 'unexpected output')
                else:
                    value = json.loads(p.stdout)
                    require(
                        value.pop('reproduced') and same(value, json.loads(out.read_bytes())),
                        'wrong replay',
                    )
            if expected == 1:
                require(value['difference']['path'] == ['result'], 'wrong observation')
                if label == 'reduction budget':
                    require(value['shrink']['status'] == 'unknown', 'cut not marked')
                else:
                    require(value['reduced']['args'] == [5], 'expected the boundary case')
            print('PASS', label, value['status'], value['checked'], value.get('shrink', ''), flush=True)


if __name__ == '__main__':
    truth_tables()
    exercise()
    corpus()
