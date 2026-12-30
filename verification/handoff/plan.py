"""Bind an explicit adapter plan to one checked module. No executable lowering."""

from __future__ import annotations

from collections import defaultdict
import json

from abi_peer import unique
from mutation_model import Inconclusive, confirm_violation
from mutation_sites import Body, digest
from semantic_verify import checked

from . import (
    Area,
    At,
    Branch,
    Call,
    Change,
    Contract,
    Fixed,
    Gate,
    Link,
    Schedule,
    Stage,
    Stop,
    require,
    verify,
)
from .execution import execute, identity
from .forward import MAX_NODES


def record(args, required, optional=()):
    require(
        isinstance(args, dict) and set(required) <= args.keys() <= set(required) | set(optional),
        f'expected fields {", ".join(required)} and optional {", ".join(optional)}',
    )


def read_plan(source, module, text):
    doc = json.loads(text, object_pairs_hook=unique)
    record(doc, ('format', 'version', 'areas', 'calls', 'links', 'steps', 'examples'), ('gates', 'fixed'))
    require(
        doc['format'] == 'aid.handoff.plan' and type(doc['version']) is int and doc['version'] == 1,
        'unsupported handoff plan',
    )
    require(isinstance(doc['calls'], dict), 'expected a map of calls')
    for key in ('areas', 'links', 'steps', 'examples', 'gates', 'fixed'):
        require(isinstance(doc.get(key, []), list), f'{key} must be a list')
    if len(doc['steps']) > MAX_NODES or len(doc['calls']) > MAX_NODES or len(doc['examples']) > 256:
        raise Inconclusive('handoff plan budget exceeded')
    stages = {}
    memo = {}
    for label, info in doc['calls'].items():
        record(info, ('procedure', 'accepted'))
        require(type(info['procedure']) is str and type(info['accepted']) is int, 'invalid call spec')
        key = info['procedure'], info['accepted']
        if key not in memo:
            memo[key] = Stage.bind(source, module, *key)
        stages[label] = memo[key]
    steps = []
    for spec in doc['steps']:
        op = spec['op']
        data = {k: v for k, v in spec.items() if k != 'op'}
        if op == 'call':
            record(data, ('label', 'args', 'ok', 'fail'), ('test',))
            require(isinstance(data['args'], list), 'expected ordered arguments')
            args = tuple(a if type(a) is int else At(**a) for a in data.pop('args'))
            steps.append(Call(**data, stage=stages[data['label']], args=args))
        elif op == 'branch':
            steps.append(Branch(**data))
        elif op == 'stop':
            steps.append(Stop(**data))
        elif op in ('write', 'acquire', 'move', 'drop', 'loan', 'edit', 'end'):
            at = At(**data.pop('at'))
            steps.append(Change(**data, op=op, at=at))
        else:
            raise ValueError(f'unknown handoff operation {op!r}')
    limits = []
    links = []
    for item in doc['links']:
        link = Link(**{k: v for k, v in item.items() if k != 'upper'})
        links.append(link)
        if 'upper' in item:
            limits.append((link, item['upper']))
    plan = Schedule(tuple(Area(**row) for row in doc['areas']), tuple(steps))
    contract = Contract(
        tuple(stages.items()),
        tuple(links),
        tuple(Gate(**r) for r in doc.get('gates', [])),
        tuple(Fixed(**r) for r in doc.get('fixed', [])),
    )
    return plan, contract, limits, doc['examples']


def conjunction(items):
    if len(items) == 1:
        return items[0]
    middle = len(items) // 2
    return f'({conjunction(items[:middle])} && {conjunction(items[middle:])})'


def clauses(contract, limits):
    """Prove the two directions separately. No assumptions about the calling code."""
    stages = dict(contract.calls)
    produced = defaultdict(list)
    needed = defaultdict(list)
    used = 0
    for link, upper in limits:
        require(link.source in stages and link.destination in stages, 'bounds need two calls')
        before, after = stages[link.source], stages[link.destination]
        port = next(p for p in after.ports if p.name == link.argument)
        require(
            port.mode == 'loan' and type(upper) is int and 0 <= upper < 1 << port.width,
            'a bound needs a loan and a representable upper limit',
        )
        used += port.words
        if used > 1024:
            raise Inconclusive('handoff bound budget exceeded')
        for i in range(port.words):
            produced[link.source].append(
                f'result == {before.accepted} => {link.output}[{link.start + i}] <= {upper}'
            )
            needed[link.destination].append(f'{link.argument}[{i}] <= {upper}')
    for label, conditions in needed.items():
        produced[label].append(f'{conjunction(conditions)} => result == {stages[label].accepted}')
    return produced


def recheck(label, stage, extra, source, module, rust, examples):
    """The compiler must certify added clauses and preserve IR and the original ABI."""
    body = Body(source, module, stage.symbol)
    at = body.opening
    augmented = source[:at] + ' ensures [' + ', '.join(extra) + '] ' + source[at:]
    other, err, tools = checked(augmented, module.target, rust)
    if err is None:
        require(module.ir == other.ir, 'the added linkage condition changed executable code')
        return dict(claims=extra, status='proved', frontends=tools)
    if err.code != 'E72':
        raise Inconclusive(f'{label}: could not establish the bound ({err.code})')
    c = err.counterexample
    index = c['condition'] - len(body.proc.ensures) - 1
    if not 0 <= index < len(extra) or c['cause'] != 'false':
        raise Inconclusive('failure outside the requested obligations')
    for diagnostic in tools.values():
        detail = diagnostic['counterexample']
        if (detail['condition'], detail['cause']) != (c['condition'], c['cause']):
            raise Inconclusive('frontends disagree on the failed requirement')
    # A modular counterexample may use arguments that cannot actually reach
    # this call. Accept only the words from a replayed path through this site.
    for i, example in enumerate(examples):
        for event in example['trace']['events']:
            if event.get('site') != label or str(event.get('status')) != c['result']:
                continue
            args = event['arguments']
            if any(diagnostic['counterexample']['result'] != c['result'] for diagnostic in tools.values()):
                continue
            try:
                query = confirm_violation(augmented, module, stage.symbol, err, args)
            except Inconclusive:
                continue
            return dict(
                claims=extra,
                status='counterexample',
                example=i,
                condition=c['condition'],
                failed=extra[index],
                recheck=query,
            )
    raise Inconclusive(f'{label}: no concrete path reproduced the modular counterexample')


def analyze(source, text, *, target='aarch64', rust=False, adapter=None, exits=None):
    module, err, frontends = checked(source, target, rust)
    if err:
        if err.code in ('E74', 'E90'):
            raise Inconclusive(str(err))
        raise err
    plan, contract, limits, samples = read_plan(source, module, text)
    stages = dict(contract.calls)
    examples = []
    reached = set()
    units = {p.symbol: (source, module) for p in stages.values()}
    if adapter is not None:
        from .adapter import bind_adapter

        binding = bind_adapter(plan, contract, units, exits or {}, adapter)
        results = binding.flow
    else:
        require(not exits, 'exit codes require a C adapter')
        results = verify(plan, contract)
    for item in samples:
        record(item, ('input',), ('choices',))
        trace = execute(plan, units, item['input'], choices=item.get('choices'))
        reached.update(
            e['site']
            for e in trace['events']
            if 'procedure' in e and e['status'] == stages[e['site']].accepted
        )
        examples.append(dict(**item, trace=trace))
    proofs = {}
    for label, extra in clauses(contract, limits).items():
        proofs[label] = recheck(label, stages[label], extra, source, module, rust, examples)
        if proofs[label]['status'] != 'proved':
            status = 'counterexample'
            break
    else:
        if reached != set(stages):
            raise Inconclusive('examples must exercise every accepted call')
        status = 'proved' if proofs else 'preserved'
    report = dict(
        format='aid.handoff',
        version=1 if adapter is None else 2,
        source_sha256=digest(source),
        plan_sha256=digest(text),
        wiring_sha256=identity(plan, contract),
        target=target,
        frontends=frontends,
        flow=results,
        examples=examples,
        proofs=proofs,
        status=status,
    )
    if adapter is not None:
        report['adapter'] = binding.report
        if status in ('proved', 'preserved'):
            report['adapter_ir'] = binding.ir
    return report
