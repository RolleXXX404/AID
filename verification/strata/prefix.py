"""Compose checked row updates on immutable pages, with one final bank choice."""

from __future__ import annotations

import argparse
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from check import compile_with_proofs
from objectinfo import require
from postcheck import render_clause
from verification.frontend import checked_ir
from verification.handoff import (
    Area,
    At,
    Call,
    Change,
    Contract,
    Fixed,
    Gate,
    Link,
    Rejected,
    Schedule,
    Stage,
    Stop,
    verify,
)
from verification.handoff.execution import execute, identity
from verification.handoff.forward import track
from verification.handoff.reverse import audit
from verification.handoff.report import finish, options
from verification.proof import z3_api
from verification.vector.equivalence import run as prove

SOURCE = Path(__file__).with_name('prefix.aid')
# The induction below is tied to these exact expanded, ordered clauses.
CLAUSES = {
    'clear_set': (27, 'e371e3077d26b0cd8b864b66326e92bfaf2bca4ee91dd7cab0731f3fd183a896'),
    'append_row': (103, 'b21b662ad7ed7d01f59dba8dbb255563b535f3ad94dc9a5b069ee54102f18051'),
    'seal_set': (4, '3236d5e0617e616e26e49d036a023aa263bf33b1d9479d07c7e9542237bfa0f8'),
}


def lemmas():
    # c is the appended position. q is any cell of the warehouse. old is
    # the previous bitmap word for q. The source contracts cover all 24
    # rows, so no relation between different words is needed in this step.
    header = """(set-logic QF_BV)
(set-option :timeout 5000)
(declare-const c (_ BitVec 32))
(declare-const q (_ BitVec 32))
(declare-const old (_ BitVec 32))
(define-fun bit ((x (_ BitVec 32))) (_ BitVec 32) (bvshl #x00000001 (bvand x #x0000001f)))
(define-fun row ((x (_ BitVec 32))) (_ BitVec 32) (bvlshr x #x00000005))
(define-fun present ((w (_ BitVec 32)) (x (_ BitVec 32))) Bool (distinct (bvand w (bit x)) #x00000000))
(assert (and (bvult c (_ bv768 32)) (bvult q (_ bv768 32))))
"""
    yield (
        'base',
        header
        + """(assert (or (present #x00000000 q) (bvuge (row q) (_ bv24 32))))
(check-sat)
""",
    )
    yield (
        'insert',
        header
        + """(define-fun next () (_ BitVec 32) (ite (= (row q) (row c)) (bvor old (bit c)) old))
(assert (distinct (present next q) (or (= q c) (present old q))))
(check-sat)
""",
    )
    yield (
        'count',
        """(set-logic QF_BV)
(set-option :timeout 5000)
(declare-const age (_ BitVec 32))
(declare-const n (_ BitVec 32))
(declare-const waiting (_ BitVec 32))
(assert (and (bvule waiting n) (bvult n (_ bv384 32))))
(define-fun w () (_ BitVec 32) (ite (= age #x00000000) waiting (bvadd waiting #x00000001)))
(define-fun end () (_ BitVec 32) (bvadd n #x00000001))
(assert (or (bvult w waiting) (bvugt w end) (bvule end n) (bvugt end (_ bv384 32))
            (distinct (bvsub w waiting) (ite (= age #x00000000) #x00000000 #x00000001))))
(check-sat)
""",
    )


def bind(source, target):
    module, proofs = compile_with_proofs(source, target)
    checked_ir(source, module, True)
    require(set(module.exports) == CLAUSES.keys(), 'unexpected ledger interface')
    for key, p in module.exports.items():
        text = '\n'.join(render_clause(c, p) for c in p.ensures)
        require(
            (len(p.ensures), sha256(text.encode()).hexdigest()) == CLAUSES[key],
            f'{key}: changed induction contract',
        )
    stages = {name: Stage.bind(source, module, name) for name in module.exports}
    units = {name: (source, module) for name in stages}
    return (
        stages,
        units,
        dict(
            clauses=sum(p.conditions for p in proofs),
            bytes=sum(len(p.query.encode()) for p in proofs),
            queries=sum(p.query.count('(check-sat') for p in proofs),
            sha256=sha256(source.encode()).hexdigest(),
        ),
    )


def flow(stages, count):
    require(type(count) is int and 1 <= count <= 384, 'a bank holds 1..384 rows')
    pages = [Area(f'page{i // 8}', 8 * min(8, count - i), writable=False) for i in range(0, count, 8)]
    areas = (
        *pages,
        Area('ledger', 26),
        Area('declared', 1, writable=False),
        Area('active', 1, writable=False),
        Area('choice', 1),
    )
    steps = [Call('start', stages['clear_set'], (At('ledger'),), 'row0', 'reject')]
    links = []
    fixed = []
    for i in range(count):
        label = f'row{i}'
        prev = f'row{i - 1}' if i else 'start'
        nxt = f'row{i + 1}' if i + 1 < count else 'seal'
        page = f'page{i // 8}'
        offset = 8 * (i % 8)
        steps.append(Call(label, stages['append_row'], (At('ledger'), At(page, offset), i), nxt, 'reject'))
        links.append(Link(prev, 'state', 0, label, 'state'))
        links.append(Link(None, page, offset, label, 'row'))
        fixed.append(Fixed(label, 'n', i))
    steps.append(
        Call(
            'seal',
            stages['seal_set'],
            (At('ledger'), count, At('declared'), At('active'), At('choice')),
            'switch',
            'reject',
        )
    )
    last = f'row{count - 1}'
    links.extend(
        (
            Link(last, 'state', 0, 'seal', 'state'),
            Link(None, 'declared', 0, 'seal', 'declared'),
            Link(None, 'active', 0, 'seal', 'active'),
            Link('seal', 'choice', 0, 'switch', 'choice'),
            Link(last, 'state', 0, 'switch', 'ledger'),
            Link(None, 'active', 0, 'reject', 'active'),
        )
    )
    fixed.append(Fixed('seal', 'total', count))
    contract = Contract(
        tuple((step.label, step.stage) for step in steps),
        tuple(links),
        (Gate('seal', 'switch'),),
        tuple(fixed),
    )
    return Schedule(areas, (*steps, Stop('switch'), Stop('reject'))), contract


def memory(count, *, active=0, waiting=None, declared=None, override=None):
    if waiting is None:
        waiting = min(69, count)
    result = dict(
        active=[active],
        choice=[active],
        declared=[waiting if declared is None else declared],
        ledger=[0xFFFFFFFF] * 26,
    )
    for i in range(count):
        pos = (override or {}).get(i, (197 * i + 31) % 768)
        row = [pos, 0, i % 4, 180, 0, int(i < waiting), pos, 0]
        result.setdefault(f'page{i // 8}', []).extend(row)
    return result


def reference(initial, count):
    positions = set()
    waiting = 0
    for i in range(count):
        page = initial[f'page{i // 8}']
        offset = 8 * (i % 8)
        cell = page[offset]
        if cell >= 768 or cell in positions:
            return positions, waiting, i
        positions.add(cell)
        waiting += page[offset + 5] != 0
    return positions, waiting, None


def run(plan, units, initial, count):
    result = execute(plan, units, initial, trace_words=False)
    words = result['storage']['ledger']
    positions, waiting, failed = reference(initial, count)
    actual = {x for x in range(768) if words[x // 32] & (1 << (x % 32))}
    require(
        actual == positions and words[24:] == [waiting, len(positions)], 'wrong bitmap or prefix counts'
    )
    accepted = failed is None and waiting == initial['declared'][0] and initial['active'][0] < 2
    require(result['stop'] == ('switch' if accepted else 'reject'), 'wrong final decision')
    require(result['storage']['active'] == initial['active'], 'active bank mutated while checking')
    require(result['storage']['choice'][0] == initial['active'][0] ^ int(accepted), 'wrong proposed bank')
    if failed is not None:
        require(result['events'][-1]['site'] == f'row{failed}', 'failed at an unrelated row')
    return result


def denied(plan, contract):
    failures = []
    for check in (track, audit):
        try:
            check(plan, contract)
        except Rejected as ex:
            failures.append(str(ex))
        else:
            raise ValueError(f'{check.__name__} accepted an invalid schedule')
    return failures


def controls(stages, units):
    count = 9
    plan, contract = flow(stages, count)
    start, *rows, seal, switch, reject = plan.steps

    def changed(*nodes):
        return replace(plan, steps=nodes)

    results = {}
    for i in range(26):
        event = Change('replace', 'write', At('ledger', i), 'seal', 0)
        candidate = changed(start, *rows[:-1], replace(rows[-1], ok='replace'), event, seal, switch, reject)
        denied(candidate, contract)
    bad = changed(
        start, *rows[:-1], replace(rows[-1], args=(At('ledger'), At('page0'), 8)), seal, switch, reject
    )
    results['previous_page'] = denied(bad, contract)
    bad = changed(
        start, *rows[:-1], replace(rows[-1], args=(At('ledger'), At('page1'), 7)), seal, switch, reject
    )
    results['reused_ordinal'] = denied(bad, contract)
    bad = changed(start, *rows[:-2], replace(rows[-2], ok='switch'), rows[-1], seal, switch, reject)
    results['early_switch'] = denied(bad, contract)
    bad = changed(start, *rows, replace(seal, fail='switch'), switch, reject)
    results['ignore_rejection'] = denied(bad, contract)
    edit = Change('after', 'write', At('choice'), 'switch', 1)
    results['late_write'] = denied(
        changed(start, *rows, replace(seal, ok='after'), edit, switch, reject), contract
    )
    # A concrete stale count can make the local seal succeed on a false header.
    event = Change('lie', 'write', At('ledger', 24), 'seal', 8)
    forged = changed(start, *rows[:-1], replace(rows[-1], ok='lie'), event, seal, switch, reject)
    reasons = denied(forged, contract)
    initial = memory(9, declared=8)
    ok = run(plan, units, initial, 9)
    wrong = execute(forged, units, initial, trace_words=False)
    require(ok['stop'] == 'reject' and wrong['stop'] == 'switch', 'missing forged-count counterexample')
    return dict(rejected=results, forgery=dict(input=initial, refused=reasons, original=ok, modified=wrong))


def model(target, all_counts):
    source = SOURCE.read_text(encoding='ascii')
    stages, units, proof = bind(source, target)
    solver = z3_api()
    obligations = {}
    for key, query in lemmas():
        prove(solver, query)
        obligations[key] = dict(bytes=len(query), sha256=sha256(query.encode()).hexdigest())
    print('PASS 134 source conditions, two frontends and 3 independent QF_BV induction steps', flush=True)
    tested = range(1, 385) if all_counts else (1, 7, 8, 9, 16, 383, 384)
    transferred = 0
    for count in tested:
        plan, contract = flow(stages, count)
        report = verify(plan, contract)
        require(report['words'] == 34 * count + 56, 'wrong word-transfer count')
        transferred += report['words']
    print(
        f'PASS {len(tested)} bank sizes, {transferred} word links and independent backward checks',
        flush=True,
    )
    traces = {}
    for count in (1, 7, 8, 9, 16, 383, 384):
        plan, contract = flow(stages, count)
        for live in (0, 1):
            run(plan, units, memory(count, active=live), count)
        for args in (dict(declared=count + 1), dict(override={count - 1: 768}), dict(active=2)):
            run(plan, units, memory(count, **args), count)
    for i in range(8, 384, 8):
        first = (197 * (i - 1) + 31) % 768
        run(plan, units, memory(384, override={i: first}), 384)
    for label, initial in (
        ('valid', memory(384)),
        ('underreported', memory(384, declared=68)),
        ('coincident', memory(384, override={8: (197 * 7 + 31) % 768})),
    ):
        result = run(plan, units, initial, 384)
        traces[label] = dict(
            stop=result['stop'],
            state=result['storage']['ledger'],
            last=result['events'][-1],
            choice=result['storage']['choice'],
            steps=len(result['events']),
        )
    require(
        traces['underreported']['stop'] == 'reject' and traces['valid']['stop'] == 'switch',
        'did not distinguish 68 and 69',
    )
    events = controls(stages, units)
    print(
        'PASS 47 cross-page duplicates, 69 vs 68 waiters, invalid positions and active bank; 26 stale words and 6 schedule changes refused'
    )
    return dict(
        format='aid.strata.prefix',
        version=1,
        target=target,
        all_counts=all_counts,
        model_sha256=identity(plan, contract),
        proofs=proof,
        lemmas=obligations,
        transferred=transferred,
        examples=traces,
        controls=events,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', default='aarch64', choices=('aarch64', 'riscv64', 'x86_64', 'wasm32'))
    parser.add_argument('--all-counts', action='store_true')
    options(parser)
    args = parser.parse_args()
    finish(args, model(args.target, args.all_counts))


if __name__ == '__main__':
    main()
