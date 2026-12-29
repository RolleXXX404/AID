#!/usr/bin/env python3
"""Check positive and negative contracts with an independent source oracle.

The two compilers translate different representations. Replay their actual
SMT-LIB exports in fresh contexts and compare acceptance, positions and raw IR.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]
from check import compile_source, compile_with_proofs
from postcheck import Obligations
from specialize import specialize
from syntax import AidError
from verification.frontend import OUT, RUST
from verification.proof import require, z3_api
from verification.rust_frontend import Corpus, token_changes
from test_unknown import cases as unknown_cases, check_location
from test_unknown_export import validate_dump

CONTRACTS = ROOT / 'examples/contracts'


def cases():
    relay = (CONTRACTS / 'relay.aid').read_text(encoding='ascii')
    for path in sorted(CONTRACTS.glob('*.aid')):
        yield path.read_text(encoding='ascii'), 'OK'
    yield specialize(relay, 'expected', 0xFFFF_FFFF_FFFF_FFFF), 'OK'
    triple = (CONTRACTS / 'fanout.aid').read_text(encoding='ascii')
    resources = ('dst', 'log', 'src')
    for order in permutations(resources):
        fixed = triple.replace('ordered [dst, log, src]', 'ordered [' + ', '.join(order) + ']')
        refusal = {'dst': 'cancel dst', 'log': 'cancel log', 'src': 'retain src'}
        fixed = fixed.replace('cancel dst, cancel log, retain src', ', '.join(refusal[k] for k in order))
        for actual in permutations(resources):
            decisions = {'dst': 'publish dst', 'log': 'publish log', 'src': 'consume src'}
            src = fixed.replace(
                'publish dst, publish log, consume src', ', '.join(decisions[k] for k in actual)
            )
            if src != triple:
                yield src, 'OK' if order == actual else 'E61'
    for old, new, status in [
        ('stage log.lane = 2;', 'stage log.lane = 1;', 'E72'),
        ('stage dst.lane = FAST_LANE;', '', 'E37'),
        ('stage log.kind = kind;', 'stage log.kind = Priority.Normal;', 'E72'),
        ('stage log.kind = kind;', 'stage log.kind = FanoutResult.Ok;', 'E55'),
        ('let kind = src.kind;', 'let kind = Priority.Normal;', 'E38'),
        ('publish log, consume src', 'publish log, retain src', 'E33'),
        ('stage log.tag = expected;', 'stage log.tag = 0;', 'E72'),
        ('publish dst, publish log, consume src', 'publish dst, publish dst, consume src', 'E61'),
    ]:
        require(triple.count(old) == 1, f'missing three-resource mutation {old}')
        yield triple.replace(old, new), status
    for old, new, status in [
        ('stage output.count = next;', 'stage output.count = 0;', 'E72'),
        ('stage output.tag = expected;', 'stage output.tag = next;', 'E72'),
        ('published(output) => output.tag', 'cancelled(output) => output.tag', 'E72'),
        ('input.tag != expected', 'input.tag == expected', 'E72'),
        ('published(output) && consumed(input)', 'cancelled(output) || retained(input)', 'E72'),
        ('result == Relay.Stale', 'result == Relay.Overflow', 'E72'),
        ('result != Relay.Ok', 'result != 0', 'E71'),
        ('output.count == input.count + 1', 'output.count == result', 'E71'),
        ('input.tag != expected', 'input.tag != next', 'E70'),
        ('consumed(input)', 'published(input)', 'E70'),
        ('output.count == input.count + 1', 'output.count', 'E71'),
        ('add_checked(input.count', 'add_checked(expected', 'E38'),
        ('stage output.tag = expected;', '', 'E32'),
        ('publish output, consume input', 'consume input, publish output', 'E61'),
        ('ordered [output, input]', 'ordered [input, input]', 'E60'),
        ('stage output.tag', 'stage output.tga', 'E51'),
        ('Relay.Stale', 'Relay.Stlae', 'E52'),
        ('retain input] -> Relay.Stale', 'retain input] -> Relay.Ok', 'E33'),
    ]:
        require(old in relay, f'missing relay mutation {old}')
        yield relay.replace(old, new, 1), status

    for w in (32, 64):
        limit = (1 << w) - 1
        identity = f'proc f(x:u{w})->u{w} uses[] ensures [CLAIM] {{return x;}}'
        for claim, expected in [
            ('result==x', 'OK'),
            ('result!=x', 'E72'),
            ('!(result!=x)', 'OK'),
            ('result<x || result==x', 'OK'),
            ('x==1 => x==2 => result==3', 'OK'),
            ('x==0 || result-1<x', 'OK'),
            ('result-1<x || x==0', 'E72'),
            (f'x=={limit} || result+1>x', 'OK'),
            (f'x!={limit} && result+1>x', 'E72'),
            ('result==x<<0', 'OK'),
            (f'result==x>>{w}', 'E72'),
            (f'bits(result,0,{w})==x', 'OK'),
            (f'bits(result,1,{w})==x', 'E71'),
            ('result==code(x)', 'E71'),
            ('x==1 && x', 'E71'),
            ('!x', 'E71'),
            ('unknown==x', 'E70'),
            ('acquire(x)==x', 'E70'),
            ('', 'E70'),
        ]:
            yield identity.replace('CLAIM', claim), expected
        for op, token, bound in [
            ('add', '+', f'x<{limit}'),
            ('sub', '-', 'x>=1'),
            ('mul', '*', f'x<={limit // 2}'),
        ]:
            n = 2 if op == 'mul' else 1
            header = (
                f'proc f(x:u{w})->u{w} uses[] ensures {bound} => result==x{token}{n}; '
                f'ensures !({bound}) => result==0;'
            )
            body = f'{{let t={op}_checked(x,{n}) else {{return 0;}} return t;}}'
            yield header + body, 'OK'
            yield header + body.replace('return 0;', 'return 1;'), 'E72'
            yield header + body.replace('return t;', 'return 2;'), 'E72'
            modular = f'proc f(x:u{w})->u{w} uses[] ensures [result==x{token}%{n}] {{return x{token}%{n};}}'
            yield modular, 'OK'
            yield modular.replace('%', '', 1), 'E72'
        wire = (
            f'wire W:u{w}{{k:0..3;_:3..{w};}} proc f(x:u{w})->u{w} uses[] '
            'ensures [result == W.pack(k=W.k(x))] {return x & 7;}'
        )
        yield wire, 'OK'
        yield wire.replace('k=W.k(x)', 'k=x'), 'E72'
        yield wire.replace('x & 7', 'x & 3'), 'E72'
        snapshot = (
            f'proc f(s:signal<u{w}>)->u{w} uses[acquire(s)] ensures [result==0] '
            '{let x=acquire(s);let y=acquire(s);return x ^ y;}'
        )
        yield snapshot, 'E72'
        yield snapshot.replace('let y=acquire(s)', 'let y=x'), 'OK'
        prefix = (
            f'proc f(n:u{w})->u32 uses[] ensures [result==1 => n>=1 && n<=256 && (n & (n-1))==0] '
            '{guard n>=1 else{return 0;}guard n<=256 else{return 0;}'
            'guard (n & (n-1))==0 else{return 0;} return 1;}'
        )
        yield prefix, 'OK'
        yield prefix.replace('n<=256', 'n<=128', 1), 'E72'
    src = (
        'enum Op:u32{A=2;B=9;} record R{k:Op;} proc f(v:R)->Op uses[read(v)] '
        'ensures [result==v.k, code(result)==2 || code(result)==9] {return v.k;}'
    )
    yield src, 'OK'
    yield src.replace('code(result)==9', 'code(result)==8'), 'E72'
    yield src.replace('result==v.k', 'result==2'), 'E71'
    yield src.replace('result==v.k', 'result<v.k'), 'E71'
    view = (
        'proc f(a:view<u32,2>,i:u32)->u32 uses[read(a)] ensures [i==0 => result==a[0], '
        'i==1 => result==a[1], i>1 => result==7] {guard i<2 else{return 7;} return a[i];}'
    )
    yield view, 'OK'
    yield view.replace('a[1]', 'a[0]'), 'E72'
    yield view.replace('a[1]', 'a[2]'), 'E24'
    yield view.replace('a[1]', 'a[i]'), 'E70'
    joined = (
        'proc split(a:slot<u32,1>,b:slot<u32,1>,x:u32)->u32 '
        'uses[publish(a) on 0,publish(b) on 1] ordered [a,b] '
        'ensures [x==0 => published(a) && a[0]==1 && cancelled(b), '
        'x!=0 => cancelled(a) && published(b) && b[0]==4] {'
        'if x==0{stage a[0]=1;stage b[0]=2;}else{stage b[0]=4;stage a[0]=3;}'
        'if x==0{finish [publish a,cancel b]->0;}else{finish [cancel a,publish b]->1;}}'
    )
    yield joined, 'OK'
    yield joined.replace('stage b[0]=4', 'stage b[0]=2'), 'E72'
    yield joined.replace('stage b[0]=4;', ''), 'E37'
    yield joined.replace('a[0]==1', 'b[0]==2'), 'E72'
    # The number of abstract states must not grow as 2^32.
    parts = ['proc fan(q:slot<u32,32>,x:u32)->u32 uses[publish(q) on 0]']
    parts.append('ensures [' + ', '.join(f'q[{i}]==bits(x,{i},1)' for i in range(32)) + '] {')
    for i in range(32):
        parts.append(f'if (x & {1 << i})==0 {{stage q[{i}]=0;}}else{{stage q[{i}]=1;}}')
    fan = '\n'.join(parts) + '\npublish q->0;}'
    yield fan, 'OK'
    yield fan.replace('q[31]=1;', 'q[31]=0;'), 'E72'


def replay(solver, text, count):
    require(
        text.count('(check-sat)') == count and text.startswith('(set-logic QF_BV)\n'),
        'wrong proof envelope',
    )
    cfg = solver.Z3_mk_config()
    ctx = solver.Z3_mk_context(cfg)
    solver.Z3_del_config(cfg)
    try:
        answers = solver.Z3_eval_smtlib2_string(ctx, text.encode('ascii')).decode('ascii').split()
        require(answers == ['unsat'] * count, f'cannot replay proof: {answers}')
    finally:
        solver.Z3_del_context(ctx)


def rust(*args, expected=0, env=None, source=''):
    p = subprocess.run([RUST, *args], input=source, text=True, capture_output=True, env=env, timeout=40)
    require(
        p.returncode == expected and not (p.stdout if expected else p.stderr),
        f'bad Rust CLI result {p.returncode} {p.stderr[:500]}',
    )
    return p.stderr if expected else p.stdout


def check_diagnostics(with_rust):
    source = ROOT / 'verification/broken_protocol.aid'
    compilers = [[sys.executable, '-B', ROOT / 'aidc.py']]
    if with_rust:
        compilers.append([RUST])
    expected = [
        (8, 5, 12, 'E32', None),
        (14, 12, 16, 'E55', None),
        (19, 5, 11, 'E61', None),
        (22, 56, 58, 'E72', 'false'),
        (27, 20, 22, 'E72', 'undefined'),
    ]
    for cmd in compilers:
        p = subprocess.run(
            [*cmd, 'check', source, '--keep-going', '--diagnostic-format=json'],
            text=True,
            capture_output=True,
            timeout=45,
        )
        require(p.returncode == 1 and not p.stdout, 'partial output from a failed module')
        items = json.loads(p.stderr)
        positions = [
            (x['line'], x['column'], x['end_column'], x['code'], x.get('counterexample', {}).get('cause'))
            for x in items
        ]
        require(positions == expected, f'diagnostic drift: {positions}')
        require(all(item['help'] and item['notes'] for item in items), 'incomplete protocol diagnostic')
        result = items[-2]['counterexample']
        require(int(result['result']) == (int(result['inputs']['x']) + 1) % (1 << 32), 'wrong wrap witness')
        require(
            items[-1]['counterexample']['actions'] == [dict(action='cancel', resource='q')],
            'lost cancelled output witness',
        )
    print(f'PASS --keep-going: five protocol errors and two counterexamples in {len(compilers)} CLI(s)')


def check_rust_cli():
    relay = (CONTRACTS / 'relay.aid').read_text(encoding='ascii')
    wrong = relay.replace('stage output.count = next;', 'stage output.count = 0;')
    with tempfile.TemporaryDirectory(prefix='aid-proof-') as tmp:
        root = Path(tmp)
        item = root / 'bad "имя"\\.aid'
        item.write_text(wrong, encoding='ascii')
        out = root / 'out'
        out.write_bytes(b'keep')
        for action in ('check', 'raw', 'prove'):
            error = json.loads(rust(action, item, '--diagnostic-format=json', '-o', out, expected=1))
            require(
                error['code'] == 'E72' and error['file'] == str(item) and error['notes'][0]['line'] == 22,
                'bad proof diagnostic',
            )
            witness = error['counterexample']
            values = witness['inputs']
            require(
                witness['cause'] == 'false'
                and witness['condition'] == 5
                and witness['result'] == '0'
                and values['expected'] == values['input.tag']
                and int(values['input.count']) < 2**64 - 1
                and witness['actions']
                == [dict(action='publish', resource='output'), dict(action='consume', resource='input')],
                'bad proof witness',
            )
            require(out.read_bytes() == b'keep', 'failed proof modified output')
        hint = json.loads(
            rust(
                'check',
                '-',
                '--diagnostic-format',
                'json',
                expected=1,
                source=relay.replace('output.count = next', 'output.coutn = next'),
            )
        )
        require(
            hint['replacement'] == 'count' and hint['notes'][0]['line'] == 2, 'missing field suggestion'
        )
        require(rust('explain', 'E51') == 'E51 ' + hint['help'] + '\n', 'unknown help text')
        empty = dict(os.environ, PATH=tmp)
        rust('check', '-', env=empty, source='proc f()->u32 uses[]{return 0;}')
        contract = 'proc f()->u32 uses[] ensures [result==0] {return 0;}'
        for response in (None, 'unknown', '', 'sat', 'unsat unsat'):
            if response is not None:
                fake = root / 'z3'
                fake.write_text(
                    '#!/bin/sh\nwhile read -r line; do :; done\necho "' + response + '"\n', encoding='ascii'
                )
                fake.chmod(0o700)
            err = json.loads(
                rust('check', '-', '--diagnostic-format=json', expected=1, env=empty, source=contract)
            )
            require(err['code'] == 'E74', f'inconclusive solver output accepted: {response!r}')
        product = 'proc f(x:u32,y:u32)->u32 uses[] ensures [x==0 => x*y==0]{return x;}'
        fake.write_text('#!/bin/sh\nwhile read -r line; do :; done\necho unknown\n', encoding='ascii')
        error = json.loads(
            rust('check', '-', '--diagnostic-format=json', expected=1, env=empty, source=product)
        )
        require(error['code'] == 'E74' and 'counterexample' not in error, 'inconclusive product accepted')
        # Exercise the actual command protocol, including the second request
        # for a concrete model when the first reply is SAT.
        bad = 'proc f(x:u32)->u32 uses[] ensures [result!=x] {return x;}'
        good = '((p0 #x00000000) (ret #x00000000) (site #x00000000) (coverage #x00000001) (d0 #x00000001))'
        for reply, expected in (
            (good, 'E72'),
            (good[1:], 'E74'),
            (good[:-1], 'E74'),
            (good.replace(') (ret', ' ret'), 'E74'),
            (good.replace('p0 #x00000000', 'p0 #x0000000100000000'), 'E74'),
            (good.replace('p0 #x00000000', 'p0 #x0'), 'E74'),
            (good.replace('p0', 'site'), 'E74'),
            (good + ' extra', 'E74'),
        ):
            fake.write_text(
                '#!/bin/sh\nmodel=0\nwhile read -r line; do\n'
                'case "$line" in *get-value*) model=1 ;; esac\ndone\n'
                f'echo sat\nif [ "$model" = 1 ]; then echo \'{reply}\'; fi\n',
                encoding='ascii',
            )
            result = json.loads(
                rust('check', '-', '--diagnostic-format=json', expected=1, env=empty, source=bad)
            )
            require(result['code'] == expected, f'bad witness handling: {reply!r}')
            require(('counterexample' in result) == (expected == 'E72'), 'misleading witness')
    print('PASS Rust proof CLI: diagnostics, 6 solver failures and 8 model controls', flush=True)


def check_unknown_locations():
    # No real timeout is required. Native Z3 returns one status per question.
    # The C adapter stops at the first inconclusive question and preserves its reason.
    count = 0
    with tempfile.TemporaryDirectory(prefix='aid-proof-phase-') as tmp:
        root = Path(tmp)
        main, lib, out = root / 'main.aid', root / 'lib.aid', root / 'out.ll'
        dump = root / 'unknown.smt2'
        prefixes = {}
        for bridge in (False, True):
            tool = root / ('python3' if bridge else 'z3')
            for case_number, case in enumerate(unknown_cases()):
                main.write_text(case.source, encoding='ascii')
                args = ['raw', main, '--diagnostic-format=json', '-o', out, '--dump-unknown', dump]
                if case.library:
                    lib.write_text(case.library, encoding='ascii')
                    args += ['--module', lib]
                reply = case.reply
                if bridge:
                    index = case.proof.get('claim')
                    reply = f'unknown {index - 1 if index is not None else "entry"} timeout'
                preliminary = 'unsat' if bridge else 'sat unsat'
                tool.write_text(
                    '#!/bin/sh\ncall=0\nwhile IFS= read -r line; do\n'
                    'case "$line" in *arg2_0*) call=1 ;; esac\ndone\n'
                    f'if [ {int(bool(case.library))} = 1 ] && [ "$call" = 0 ]; then\n'
                    f'  echo "{preliminary}"\nelse\n  echo "{reply}"\nfi\n',
                    encoding='ascii',
                )
                tool.chmod(0o700)
                data = json.loads(rust(*args, expected=1, env=dict(os.environ, PATH=tmp)))
                check_location(case, data, 'timeout' if bridge else None)
                require(data['file'] == str(main) and not out.exists(), 'wrong file or IR on UNKNOWN')
                program = validate_dump(dump, case, data['proof'])
                if not bridge:
                    prefixes[case_number] = program
                else:
                    require(program == prefixes[case_number], 'different UNKNOWN transcript')
                    if not case.library:
                        verified = rust('prove', main, '--format=smt2')
                        require(verified.startswith(program), 'unproved export changed the solver prefix')
                if case.proof.get('family'):
                    saved = dump.read_bytes()
                    other = json.loads(rust(*args, expected=1, env=dict(os.environ, PATH=tmp)))
                    require(other['code'] == 'E74' and 'cannot write UNKNOWN' in other['notes'][-1]['message'],
                            'missing write error or lost UNKNOWN')
                    require(saved == dump.read_bytes() and not out.exists(), 'replaced an existing file')
                dump.unlink()
                count += 1
            tool.unlink()
    print(f'PASS Rust E74: {count} precise diagnostics, exact query prefixes, no IR', flush=True)


def check_product_witnesses():
    # Keep solver-dependent Rust checks in the full profile. The portable
    # corpus and cargo test can still run on a host without a solver.
    rust(
        'check', '-', source='fn f(v:loan view<u32,1>,x:u32)->u32 uses[read(v)] requires [v[0]==x] = v[0];'
    )
    for width in (32, 64):
        prefix = f'proc product(x:u{width},y:u{width})->u{width} uses[]'
        good = prefix + ' ensures [result==(x&255)*(y&65535)] {return (x&255)*(y&65535);}'
        query = rust('prove', '-', '--format', 'smt2', '--proc', 'product', source=good)
        require(
            '(set-option :timeout 5000)' in query
            and f'(_ zero_extend {width})' in query
            and query.count('; aid: symbolic product') == query.count('(check-sat-using') == 1,
            'lost product definedness or strategy',
        )
        bad = prefix + ' ensures [result==x*y] {return x*%y;}'
        result = json.loads(rust('check', '-', '--diagnostic-format=json', expected=1, source=bad))
        witness = result['counterexample']
        x, y = (int(witness['inputs'][name]) for name in ('x', 'y'))
        require(
            result['code'] == 'E72' and witness['cause'] == 'undefined' and x * y >= 1 << width,
            'incorrect product counterexample',
        )
    print('PASS Rust product checks: full u32/u64 overflow witnesses and fixed 5000 ms limit', flush=True)


def check_large_batch(with_rust):
    # 12,288 "unsat\n" replies exceed a 64 KiB pipe before all questions
    # have been sent. The negative control fails only on the last assertion.
    count = 12_288
    base = 'proc f(x:u32)->u32 uses[] ensures [' + 'result==x,' * (count - 1)
    good = base + 'result==x] {return x;}'
    bad = base + 'result!=x] {return x;}'
    _, (proof,) = compile_with_proofs(good)
    require(proof.conditions == count and proof.query.count('(check-sat)') == count, 'lost claims')
    try:
        compile_source(bad)
    except AidError as ex:
        require(ex.code == 'E72' and ex.counterexample['condition'] == count, 'wrong final failure')
    else:
        raise ValueError('lost the final postcondition')
    if with_rust:
        (summary,) = json.loads(rust('prove', '-', source=good))
        require(summary['conditions'] == count and summary['status'] == 'proved', 'incomplete Rust batch')
        error = json.loads(rust('check', '-', '--diagnostic-format=json', expected=1, source=bad))
        require(
            error['code'] == 'E72' and error['counterexample']['condition'] == count, 'wrong Rust failure'
        )
    print(f'PASS large batch: {count} claims and final E72 in {1 + int(with_rust)} front ends', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true')
    args = parser.parse_args()
    check_diagnostics(args.rust)
    check_large_batch(args.rust)
    corpus = Corpus()
    counts = Counter()
    for source, expected in cases():
        try:
            mod = corpus.record(source)
        except AidError as ex:
            actual = ex.code
            if actual == 'E72':
                counts[ex.counterexample['cause']] += 1
        else:
            actual = 'OK'
            counts['conditions'] += sum(len(p.ensures) for p in mod.procs.values())
        require(actual == expected, f'wanted {expected}, got {actual}: {source}')
    print(
        f'PASS contract corpus: {len(corpus.cases)} programs, {corpus.codes["OK"]} accepted, '
        f'{counts["conditions"]} clauses proved, {counts["false"]} false, '
        f'{counts["undefined"]} undefined, {len(corpus.cases) - corpus.codes["OK"] - corpus.codes["E72"]} static errors',
        flush=True,
    )
    if args.rust:
        for profile in ('debug', 'release'):
            corpus.compare(OUT / profile / 'examples/check_corpus')
        check_rust_cli()
        check_unknown_locations()
        check_product_witnesses()
        mutations = Corpus()
        for path in sorted(CONTRACTS.glob('*.aid')):
            for source in token_changes(path.read_text(encoding='ascii'), ('', '0', '@', 'x')):
                mutations.add(source)
        require(mutations.codes['OK'] and mutations.codes['E72'], 'missing mutation coverage')
        print(
            f'Contract token mutations: {len(mutations.cases)}, including {mutations.codes["E72"]} E72',
            flush=True,
        )
        for profile in ('debug', 'release'):
            mutations.compare(OUT / profile / 'examples/check_corpus')
    solver = z3_api()
    for path in sorted(CONTRACTS.glob('*.aid')):
        module = compile_source(path.read_text(encoding='ascii'))
        if args.rust:
            summary = json.loads(rust('prove', path))
            require(
                [item['procedure'] for item in summary] == list(module.procs)
                and all(
                    item['status'] == 'proved'
                    and item['logic'] == 'QF_BV'
                    and item['conditions'] == len(module.procs[item['procedure']].ensures)
                    for item in summary
                ),
                'Rust JSON proof summary differs',
            )
        for name, proc in module.procs.items():
            n = len(proc.ensures)
            require(n > 0, f'missing postconditions in {name}')
            replay(solver, Obligations(proc, module.graphs[name]).smt2(), n)
            if args.rust:
                replay(solver, rust('prove', path, '--proc', name, '--format', 'smt2'), n)
            print(f'PASS proof replay {name}: {n} clauses, {1 + int(args.rust)} encodings', flush=True)


if __name__ == '__main__':
    main()
