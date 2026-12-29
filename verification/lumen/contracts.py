"""Replay the Lumen ticket histories and detached mutations with current frontends."""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path

from check import compile_source
from model import run
from objectinfo import require
from syntax import AidError
from verification.frontend import checked_ir
from verification.lumen import case
from verification.postconditions import rust


def histories(source):
    mod = compile_source(source, 'aarch64', loops='keep')
    checked_ir(source, mod, True)
    req = dict(row=dict(frame=9, epoch=4, plane=2, size=307200), head=0xFFFFFFFF, next=0)
    orig = dict(row=dict(frame=0, epoch=0, offset=0, length=0), tail=32, next=33)
    counts = Counter()
    for done in product((0, 7, 9, 10), repeat=4):
        for start, end in product((0, 4, 5), repeat=2):
            events = ['epoch']
            if start != 4:
                status = 1
            else:
                status = 2
                for stamp in done:
                    events.append('done')
                    if stamp:
                        status = 3
                        if stamp == 9:
                            events.append('epoch')
                            status = 0 if end == 4 else 4
                        break
            result = run(mod, 'latch', [req, orig, dict(reads=[start, end]), dict(reads=list(done)), 8])
            trace = result['events']
            require(result['result'] == status, 'unexpected ticket status')
            require([e[1] for e in trace if e[0] == 'acquire'] == events, 'changed observation order')
            releases = [e[1] for e in trace if e[0] == 'release']
            dst = result['slots']['dst']
            src = result['receipts']['src']
            if status == 0:
                require(releases == ['dst', 'src'] and src['head'] == 0, 'wrong release order or head')
                require(
                    dst == dict(row=dict(epoch=4, frame=9, offset=614400, length=307200), tail=33, next=33),
                    'invalid published descriptor',
                )
            else:
                require(not releases and not any(e[0] == 'write' for e in trace), 'write on refusal')
                require(src == req and dst == orig, 'ticket or destination changed')
            counts[status] += 1
    require(set(counts) == set(range(5)) and counts.total() == 2304, 'missing response')
    print(
        'PASS 2304 ticket histories, order, writes, releases and cursors',
        dict(sorted(counts.items())),
        flush=True,
    )


def controls(read):
    tests = json.loads(read('reports/mutations.json'))
    require(len(tests) == 18, 'missing controls')
    rejected = Counter()
    for test in tests:
        key = test['module']
        text = read(f'aid/{key}.aid')
        require(test['old'] in text, 'missing edit')
        changed = text.replace(test['old'], test['new'], 1)
        try:
            compile_source(changed, 'aarch64', loops='auto')
        except AidError as ex:
            code = ex.code
            where = ex.token.line, ex.token.col
            py = ex.counterexample if code == 'E72' else None
        else:
            raise ValueError(f'Python accepted a {key} mutation')
        result = json.loads(
            rust(
                'raw',
                '-',
                '--target',
                'aarch64',
                '--loops=auto',
                '--diagnostic-format=json',
                expected=1,
                source=changed,
            )
        )
        require(result['code'] == code == test['expected'], 'wrong diagnostic')
        require((result['line'], result['column']) == where, 'different source locations')
        if code == 'E72':
            rs = result['counterexample']
            require(
                py and (py['condition'], py['cause']) == (rs['condition'], rs['cause']),
                'different failure cause',
            )
        rejected[code] += 1
    print('PASS 18 mutations, same codes and positions, both frontends', dict(sorted(rejected.items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lumen', type=Path)
    read = case(parser.parse_args().lumen)
    histories(read('aid/lease.aid'))
    controls(read)
    print('exit 0')


if __name__ == '__main__':
    main()
