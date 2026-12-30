"""Two executions of one verified AID body, differing only in declared secrets.

The observer sees resource actions, final outputs, ordered addresses, and all
words ever stored to public views, including values overwritten before return.
This is a finite source-level question, not a machine-level timing model.
"""

from __future__ import annotations

from collections import Counter
from time import perf_counter_ns

from flow import Store
from mutation_model import MAX_EVENTS, MEMORY, Inconclusive, Side, arguments, trace, same_value, matches_model
import floatmath as fm
import floatproof
from mutation_sites import digest
from observer_policy import policy
from postcheck import any_of, word
import solver_bridge


class Observer(Side):
    def __init__(self, module, name, prefix, rule):
        super().__init__(module, name, prefix, local=rule.local, hidden=rule.hidden)
        self.rule = rule
        self.private = set()
        for token, ty in module.exports[name].params:
            key = token.s
            for i in range(ty.cells):
                if (key, i) not in rule.private:
                    continue
                # Model differences even in currently unused cells. The domain
                # of a declared secret must actually admit two distinct inputs.
                self.private.add(f'p{self.p.params[key][0]}' if ty.kind == 'int' else self.p.memory(key, i))
        for bound in rule.bounds:
            self.p.lines.append(f'(assert {bound.predicate(bound.symbol(self.p))})')

    def pack_events(self, capacity):
        super().pack_events(capacity)
        # Event tags already encode the number and order of writes. A second
        # vector therefore needs only their data, zero extended to one word.
        # The checked CFG is topological. A block contributes iff reached.
        stores = [
            (
                b.label,
                [
                    inst
                    for inst in b.instructions
                    if isinstance(inst, Store)
                    and self.p.region_events.get(id(inst), (inst.resource,))[0] not in self.rule.local
                    and (inst.resource, inst.index) not in self.rule.hidden
                ],
            )
            for b in self.graph.blocks
        ]
        width = 64 * sum(len(items) for _, items in stores)
        if not width:
            return
        state = word(0, width)
        for label, items in stores:
            if not items:
                continue
            start = state
            for inst in items:
                n = self.p.ref(inst.value)
                if fm.real(inst.value.domain):
                    isnan=floatproof.term('is_nan',inst.value.width,n)
                    self.payload_unknown.append(f'(and reach_{label} {isnan})')
                if width != inst.value.width:
                    n = f'((_ zero_extend {width - inst.value.width}) {n})'
                state = self.p.share(f'(bvor (bvshl {state} {word(64, width)}) {n})', width)
            state = self.p.share(f'(ite reach_{label} {state} {start})', width)
        self.outputs.append(state)


def relation(module, name, rule, timeout):
    left = Observer(module, name, 'l_', rule)
    right = Observer(module, name, 'r_', rule)
    if left.sites > MAX_EVENTS:
        raise Inconclusive('event comparison budget exceeded')
    lengths = Counter(r.signal for r in left.p.reads)
    if sum(n**2 for n in lengths.values()) > 65536:
        raise Inconclusive('observation selection budget exceeded')
    lines = [f'(set-logic {left.p.logic})', f'(set-option :timeout {timeout})']
    for signal, n in sorted(lengths.items()):
        index, ty = left.p.params[signal]
        lines.extend(f'(declare-const stream_{index}_{i} (_ BitVec {ty.width}))' for i in range(n))
    names = []
    for side in (left, right):
        side.encode(left.sites, lengths)
        lines.append(side.program)
        names.extend(side.prefix + k for k in side.p.inputs)
        names.extend(side.prefix + r.active for r in side.p.reads)
        names.extend([side.prefix + 'ret', side.prefix + 'coverage'])
    if left.inputs != right.inputs or not left.private <= left.inputs or left.private != right.private:
        raise Inconclusive('inconsistent input projection')
    for k in sorted(left.inputs - left.private):
        lines.append(f'(assert (= l_{k} r_{k}))')
    changes = any_of(f'(distinct l_{k} r_{k})' for k in sorted(left.private))
    lines.extend([f'(assert {changes})', '(check-sat)'])
    diffs = any_of(
        f'(distinct {left.term(a)} {right.term(b)})'
        for a, b in zip(left.outputs, right.outputs, strict=True)
    )
    if left.payload_unknown or right.payload_unknown:
        diffs = any_of([diffs, *(s.term(v) for s in (left,right) for v in s.payload_unknown)])
    lines.append(
        f'(define-fun claim0 () Bool (and (= l_coverage #x00000001) (= r_coverage #x00000001) (not {diffs})))'
    )
    return left, right, '\n'.join(lines) + '\n', names


def public(out, local, hidden=()):
    events = []
    for event in out['events']:
        op, key = event[:2]
        if op in MEMORY:
            concealed = op == 'store' and (key in local or (key, event[2]) in hidden)
            # Only the stored value is hidden. For a record block the row
            # and field are both part of the observable address.
            events.append(event[:-1] if concealed else event)
    return dict(
        result=out['result'],
        actions=out['actions'],
        cursors=out['cursors'],
        slots=out['slots'],
        receipts=out.get('receipts', {}),
        objects={
            k: ([None if (k, i) in hidden else x for i, x in enumerate(v)] if type(v) is list else v)
            for k, v in out.get('objects', {}).items()
            if k not in local
        },
        observations=out['observations'],
        events=events,
    )


def replay(module, name, secret, local, inputs, *, public_words=(), assume=()):
    rule = policy(module.exports[name], secret, local, public_words, assume)
    changed = rule.validate(module.exports[name], inputs)
    runs = [trace(module, name, args, store_values=True) for args in inputs]
    visible = [public(r, rule.local, rule.hidden) for r in runs]
    keys = [key for key, v in visible[0].items() if not same_value(v, visible[1][key])]
    if not keys:
        if module.exports[name].fp:
            raise Inconclusive('no concrete difference, public NaN payload identity is not guaranteed')
        raise Inconclusive('symbolic difference did not reproduce on the original body')
    return dict(
        inputs=inputs, changed_inputs=sorted(changed), traces=runs, visible=visible, differences=keys
    )


def witness(module, name, report, left, right, model):
    if model['l_coverage'] != 1 or model['r_coverage'] != 1:
        raise Inconclusive('inconsistent path coverage')
    x, xs = left.decode(model)
    y, ys = right.decode(model)
    streams = {}
    for key in xs.keys() | ys.keys():
        a, b = xs.get(key, []), ys.get(key, [])
        length = min(len(a), len(b))
        if a[:length] != b[:length]:
            raise Inconclusive('inconsistent public observation streams')
        streams[key] = a if len(a) >= len(b) else b
    inputs = [arguments(module.exports[name], words, streams) for words in (x, y)]
    pair = replay(
        module,
        name,
        report['secret'],
        report['local'],
        inputs,
        public_words=report['public'],
        assume=report['assumptions'],
    )
    for side, observed, out in zip((left, right), (xs, ys), pair['traces'], strict=True):
        if not matches_model(out['result'], side.p.decode_word('ret', model[side.prefix + 'ret']),side.p.proc.returns) or any(
            observed.get(k, []) != v for k, v in out['observations'].items()
        ):
            raise Inconclusive('interpreter disagrees with a symbolic execution')
        order = [r.signal for r in side.p.reads if model[side.prefix + r.active]]
        if order != out['acquire_order']:
            raise Inconclusive('symbolic acquisition sequence does not replay')
    return pair


def attempt(module, name, report, query, mode, timeout, export):
    a, b, program, names = query
    check = solver_bridge.strategy(program, mode)
    script = program + f'(push 1)\n(assert (not claim0))\n{check}\n(pop 1)\n'
    if export is not None:
        export(script)
    info = dict(
        logic=a.p.logic,
        timeout_ms=timeout,
        event_sites=a.sites,
        bytes=len(script),
        queries=script.count('(check-sat'),
        sha256=digest(script),
        mode=mode,
        strategy=check,
        z3=solver_bridge.version(),
        checks=[],
    )
    answer = dict(status='UNKNOWN', relation=info)
    start = perf_counter_ns()
    try:
        try:
            failure = solver_bridge.solve(program, 1, names, mode=mode, timings=info['checks'])
        finally:
            info['solver_ns'] = perf_counter_ns() - start
        if failure is None:
            answer['status'] = 'independent'
        else:
            index, model = failure
            if index != 0:
                raise Inconclusive('invalid relational claim index')
            answer['witness'] = witness(module, name, report, a, b, model)
            answer['status'] = 'different'
    except solver_bridge.Infeasible:
        answer['reason'] = 'no admissible pair with distinct secret inputs'
    except (
        Inconclusive,
        solver_bridge.SolverError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        AssertionError,
    ) as ex:
        answer['reason'] = str(ex)
    return answer


def reconcile(left, right):
    # Both runs are predetermined. A second result never promotes an
    # inconclusive first check into an approval.
    if 'UNKNOWN' in (left['status'], right['status']):
        return dict(status='UNKNOWN', reason='one or both strategies were inconclusive')
    if left['status'] != right['status']:
        return dict(status='conflict', reason='solver strategies disagree on the same relation')
    return {k: v for k, v in left.items() if k != 'relation'}


def analyze(
    source,
    module,
    name,
    *,
    secret,
    local=(),
    public_words=(),
    assume=(),
    timeout=5000,
    export=None,
    strategy='default',
):
    if type(timeout) is not int or not 1 <= timeout <= 5000:
        raise ValueError('expected a solver timeout between 1 and 5000 ms')
    if strategy not in ('default', 'simplify', 'compare'):
        raise ValueError('unknown relation strategy')
    report = dict(
        format='aid.independence',
        version=1,
        procedure=module.source_name(name),
        target=module.target,
        source_sha256=digest(source),
        secret=sorted(secret),
        local=sorted(local),
        public=sorted(public_words),
        assumptions=list(assume),
        status='UNKNOWN',
        strategy=strategy,
        selection='fixed before solving, no retry',
        observer=[
            'result',
            'public final words',
            'resource actions and cursors',
            'ordered memory events',
            'public store values',
            'acquire history',
        ],
    )
    start = perf_counter_ns()
    try:
        if any(ty.buffer for _,ty in module.exports[name].params):
            raise Inconclusive('the two-execution observer needs a sparse buffer projection')
        rule = policy(module.exports[name], secret, local, public_words, assume)
        query = relation(module, name, rule, timeout)
        if strategy == 'compare':
            scripts = []
            runs = [
                attempt(module, name, report, query, mode, timeout, scripts.append if export else None)
                for mode in ('default', 'simplify')
            ]
            if export:
                export('(reset)\n'.join(scripts))
            report['runs'] = runs
            report.update(reconcile(*runs))
        else:
            report.update(attempt(module, name, report, query, strategy, timeout, export))
    except (Inconclusive, solver_bridge.SolverError, OSError) as exc:
        # Keep file publication errors as ordinary command failures.
        if isinstance(exc, OSError) and export is not None:
            raise
        report['reason'] = str(exc)
    report['elapsed_ns'] = perf_counter_ns() - start
    return report
