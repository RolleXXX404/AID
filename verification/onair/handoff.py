"""Prove the OnAir math links, then verify each physical handoff on all modeled paths."""

from __future__ import annotations

import argparse
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from objectinfo import require
from verification.handoff import (
    Area,
    At,
    Branch,
    Call,
    Change,
    Contract,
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
from verification.onair import case, MANIFEST
from verification.onair.pipeline import BOUND, bus_law, compose, obligations
from verification.proof import z3_api
from verification.research.matrix.compiler import compile_matrix
from verification.vector.equivalence import run as prove


def bind(read, target):
    # The transfer engine does not infer a specification from the calls.
    # Prove these independent, profile-specific implications first.
    lib = z3_api()
    lemmas = {}
    for key, query in obligations():
        prove(lib, query)
        lemmas[key] = dict(bytes=len(query), sha256=sha256(query.encode()).hexdigest())
    arm, quant, links = compose(read, target)
    matrix = compile_matrix(read('aid/bus.matrix'), target=target, opt=2, schedule='tile', strict=True)
    bus_law(matrix)
    selected = matrix.selected
    units = {
        'arm': (read('aid/policy.aid'), arm),
        'quantize': (read('aid/pcm.aid'), quant),
        'bus': (selected.source, selected.module),
    }
    stages = {name: Stage.bind(text, module, name) for name, (text, module) in units.items()}
    closure = dict(
        links=links,
        lemmas=lemmas,
        matrix=dict(
            law=matrix.summary()['law_sha256'],
            raw=selected.before.summary()['sha256'],
            optimized=selected.after.summary()['sha256'],
        ),
    )
    return units, stages, closure


def flow(stages):
    areas = (
        Area('request', 16, writable=False),
        Area('locks', 1, writable=False),
        Area('samples', 16, writable=False),
        Area('plan', 21),
        Area('scratch', 16),
        Area('output', 16),
    )
    steps = (
        Call('arm', stages['arm'], (At('plan'), At('request'), At('locks')), 'bus', 'reject'),
        Call(
            'bus',
            stages['bus'],
            (At('samples'), At('plan'), At('plan', 16), At('scratch')),
            'quantize',
            'reject',
        ),
        Call('quantize', stages['quantize'], (At('output'), At('scratch')), 'ready', 'reject'),
        Stop('ready'),
        Stop('reject'),
    )
    contract = Contract(
        tuple(stages.items()),
        (
            Link(None, 'request', 0, 'arm', 'g'),
            Link(None, 'locks', 0, 'arm', 'locks'),
            Link(None, 'samples', 0, 'bus', 'pcm'),
            Link('arm', 'dst', 0, 'bus', 'gain'),
            Link('arm', 'dst', 16, 'bus', 'pad'),
            Link('bus', 'wide', 0, 'quantize', 'x'),
            Link('quantize', 'dst', 0, 'ready', 'output'),
        ),
        (Gate('quantize', 'ready'),),
    )
    return Schedule(areas, steps), contract


def before(plan, destination, event, *, branch=False, constant=None):
    rows = []
    for node in plan.steps:
        if isinstance(node, Call) and node.ok == destination:
            node = replace(node, ok='branch' if branch else event.label)
        if node.label == destination:
            if branch:
                rows.append(Branch('branch', destination, event.label, constant))
            rows.append(event)
        rows.append(node)
    return replace(plan, steps=tuple(rows))


def input_words(active=False):
    request = [0] * 16
    if active:
        request[1] = 256
    return dict(
        request=request,
        locks=[0],
        samples=[65535] * 16,
        plan=[0] * 21,
        scratch=[0] * 16,
        output=[0x1234] * 16,
    )


def declined(plan, contract):
    messages = []
    for check in (track, audit):
        try:
            check(plan, contract)
        except Rejected as ex:
            messages.append(str(ex))
        else:
            raise ValueError(f'{check.__name__} accepted a stale or redirected argument')
    return messages


def successful(words, trace):
    # Independent integer reference. These operations apply only after
    # successful arm and bus statuses, on inputs with bounded samples.
    a, b, c = trace['events']
    require(
        [a['status'], b['status'], c['status']] == [0, 0, 0] and trace['stop'] == 'ready',
        'blocked valid path',
    )
    gain = words['request']
    pad = [(256 - sum(gain[j::4])) * 32768 for j in range(4)]
    expected = []
    for t in range(4):
        for d in range(4):
            value = pad[d] + sum(words['samples'][t * 4 + i] * gain[i * 4 + d] for i in range(4))
            require(0 <= value <= BOUND, 'intermediate out of range')
            expected.append(value)
    require(a['outputs']['dst'] == gain + pad and b['arguments'][1:3] == [gain, pad], 'wrong plan')
    require(b['outputs']['wide'] == expected == c['arguments'][1], 'wrong scratch')
    require(trace['storage']['output'] == [(x + 128) // 256 for x in expected], 'wrong rounded output')


def model(read, target='aarch64'):
    units, stages, links = bind(read, target)
    plan, contract = flow(stages)
    verified = verify(plan, contract)
    require(verified['words'] == 85, 'incomplete bindings')
    base = identity(plan, contract)
    tests = []
    for active in (False, True):
        words = input_words(active)
        successful(words, execute(plan, units, words))

    # Every output word is tested, including replacement by the
    # same integer. Version identity cannot be inferred from equal bytes.
    for area, count, destination in [
        ('plan', 20, 'bus'),
        ('scratch', 16, 'quantize'),
        ('output', 16, 'ready'),
    ]:
        for i in range(count):
            write = Change('replace', 'write', At(area, i), destination, 0)
            declined(before(plan, destination, write), contract)

    def test(name, words, modified, *, choice=None):
        reasons = declined(modified, contract)
        original = execute(plan, units, words)
        actual = execute(modified, units, words, choices=choice)
        tests.append(
            dict(
                case=name,
                plan=identity(modified, contract),
                input=words,
                branches=choice or {},
                original=original,
                modified=actual,
                refused=reasons,
            )
        )
        return original, actual

    for key, active, region, word, value in (
        ('gain', False, 'plan', 1, 256),
        ('pad', True, 'plan', 17, 8388608),
        ('wide', False, 'scratch', 15, BOUND + 1),
    ):
        dest = 'bus' if region == 'plan' else 'quantize'
        mutation = before(plan, dest, Change('replace', 'write', At(region, word), dest, value))
        original, actual = test(key, input_words(active), mutation)
        require(original['stop'] == 'ready' and actual['stop'] == 'reject', 'missing domain rejection')
        require(
            actual['events'][-1]['status'] == 1
            and actual['events'][-1]['procedure'] == 'quantize'
            and actual['storage']['output'] == input_words()['output'],
            'quantizer wrote on failure',
        )

    director = Change('interfere', 'write', At('plan', 15), 'bus', 1)
    forked = before(plan, 'bus', director, branch=True)
    original, changed = test('one-path', input_words(), forked, choice={'branch': False})
    untouched = execute(forked, units, input_words(), choices={'branch': True})
    require(
        untouched['storage'] == original['storage']
        and changed['stop'] == 'ready'
        and changed['storage']['output'][3] == 33024
        and original['storage']['output'][3] == 32768,
        'unexpected changed public sample',
    )
    verify(before(plan, 'bus', director, branch=True, constant=True), contract)
    extra = Change('side', 'write', At('plan', 20), 'bus', 8)
    verify(before(plan, 'bus', extra, branch=True), contract)

    a, b, c, *stops = plan.steps
    invalid = input_words()
    invalid['request'][0] = 1
    bypass = replace(plan, steps=(replace(a, fail='bus'), b, c, *stops))
    original, wrong = test('failure-edge', invalid, bypass)
    require(original['stop'] == 'reject' and wrong['stop'] == 'ready', 'missing failure bypass')

    # This swap preserves types, size and each individual memory bound.
    swapped = replace(b, args=(b.args[0], At('plan', 4), At('plan'), b.args[3]))
    redirected = replace(plan, steps=(a, swapped, c, *stops))
    original, wrong = test('redirect', input_words(), redirected)
    require(original['stop'] == 'ready' and wrong['stop'] == 'reject', 'missing misbinding')

    read = Change('read_again', 'acquire', At('plan', 0), 'bus', 0)
    original, wrong = test('same-value', input_words(), before(plan, 'bus', read))
    require(original['storage'] == wrong['storage'], 'same-value control changed storage')
    print(
        f'PASS {target} arm -> bus -> quantize, 5 lemmas, 33 input + 36 intermediate + 16 final words, 52 writes refused'
    )
    print(
        'PASS 7 dual traces, changed gain, pad and scratch, branch, status, pointer and identical observation'
    )
    return dict(
        format='aid.onair.handoff',
        version=1,
        manifest=MANIFEST,
        target=target,
        plan=base,
        stages={k: s.digest for k, s in stages.items()},
        proofs=links,
        verified=verified,
        tests=tests,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument('--target', choices=('aarch64', 'riscv64', 'x86_64', 'wasm32'), default='aarch64')
    options(parser)
    args = parser.parse_args()
    finish(args, model(case(args.project), args.target))


if __name__ == '__main__':
    main()
