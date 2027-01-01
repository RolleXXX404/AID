"""Opt-in return-code reachability with concrete source replay and exact read extrema.

A probe appends a single negated question to the selected procedure. Nothing in
its signature, executable body, existing clauses or dependencies is removed.
"""

from __future__ import annotations
from signedmath import signed
from floatmath import real

from collections import Counter
import subprocess
from time import monotonic_ns

from flow import Compute, Finish
from mutation_model import Inconclusive, arguments, matches_model, trace
from mutation_sites import Body, digest
from semantic_verify import checked
import solver_bridge

MAX_CODES = 256


def alternatives(terms):
    if len(terms) == 1:
        return terms[0]
    half = len(terms) // 2
    return f'({alternatives(terms[:half])} || {alternatives(terms[half:])})'


def candidates(proc, graph, codes):
    domain = proc.returns
    if proc.result == 1:
        values = list(codes or (False, True))
        if not values or any(type(v) is not bool for v in values):
            raise ValueError('expected true or false for a boolean return')
        return sorted(set(values))
    if real(domain):
        raise ValueError('outcomes requires an integer return code')
    if codes:
        values = list(codes)
    elif domain and domain.variants:
        values = [v for _, v in domain.variants]
    elif domain and domain.value_class and domain.high - domain.low < MAX_CODES:
        values = list(range(domain.low, domain.high + 1))
    else:
        values = [block.end.result.key for block in graph.blocks if isinstance(block.end, Finish)]
        if any(type(x) is not int for x in values):
            raise ValueError('a computed result needs one or more explicit --code values')
    if signed(domain):
        if not values or any(type(v) is not int or not domain.accepts(v) for v in values):
            raise ValueError(f'expected i{proc.result} return codes')
    elif not values or any(type(v) is not int or v < 0 or v >= 1 << proc.result for v in values):
        raise ValueError(f'expected unsigned u{proc.result} return codes')
    result = sorted(set(values))
    if len(result) > MAX_CODES:
        raise ValueError(f'select at most {MAX_CODES} codes with --code')
    return result


def numeric_result(proc):
    domain = proc.returns
    if domain is None or signed(domain):
        return 'result'
    if domain.value_class:
        return f'result.{domain.member}'
    return 'raw(result)' if domain.address else 'code(result)'


class Search:
    def __init__(self, source, module, name, rust, budget_ms):
        self.body = Body(source, module, name)
        self.module = module
        self.proc = module.exports[name]
        self.name = name
        self.rust = rust
        self.requests = []
        self.examples = []
        self.example_ids = {}
        self.start = monotonic_ns()
        self.deadline = self.start + budget_ms * 1_000_000

    def witness(self, data, predicate):
        expected = data.get('counterexample')
        if (
            data.get('code') != 'E72'
            or not expected
            or expected.get('cause') != 'false'
            or expected.get('condition') != len(self.proc.ensures) + 1
        ):
            raise Inconclusive(f'probe returned {data.get("code", "no result")} outside its own claim')
        observed = {k: list(map(int, v)) for k, v in expected.get('observations', {}).items()}
        args = arguments(self.proc, expected['inputs'], observed)
        out = trace(self.module, self.name, args)
        if (
            out['observations'] != observed
            or out['acquire_order'] != expected.get('acquire_order', [])
            or out['actions'] != expected['actions']
            or not matches_model(out['result'], expected['result'], self.proc.returns)
            or not predicate(out)
        ):
            raise Inconclusive('the probe model did not reproduce the requested behavior')
        example = dict(args=args, trace=out)
        key = repr(args)
        if key not in self.example_ids:
            self.example_ids[key] = len(self.examples)
            self.examples.append(example)
        index = self.example_ids[key]
        if self.examples[index] != example:
            raise Inconclusive('inconsistent observation for an earlier input')
        return index

    def ask(self, question, predicate):
        if monotonic_ns() >= self.deadline:
            raise Inconclusive('analysis time budget exhausted')
        at = self.body.opening
        src = self.body.text
        probe = src[:at] + f' ensures [!({question})] ' + src[at:]
        record = dict(predicate=question, status='UNKNOWN')
        self.requests.append(record)
        start = monotonic_ns()
        try:
            mod, err, replies = checked(probe, self.module.target, self.rust)
            if err is None:
                if mod.ir != self.module.ir:
                    raise Inconclusive('adding a question changed the executable IR')
                record['status'] = 'unreachable'
                return None
            if err.code == 'E74':
                raise Inconclusive(str(err))
            # Each independent SAT witness must reproduce on the original body.
            ids = {backend: self.witness(reply, predicate) for backend, reply in replies.items()}
            record.update(status='reachable', witnesses=ids)
            return ids['python']
        except (
            ValueError,
            RuntimeError,
            KeyError,
            IndexError,
            TypeError,
            AssertionError,
            subprocess.TimeoutExpired,
            solver_bridge.SolverError,
        ) as exc:
            record['reason'] = str(exc)
            raise Inconclusive(str(exc)) from exc
        finally:
            record['elapsed_ns'] = monotonic_ns() - start

    def extremum(self, value, test, signal, limit, initial, minimum):
        def count(which):
            return len(self.examples[which]['trace']['observations'][signal])

        best = initial
        low, high = (0, count(best)) if minimum else (count(best), limit)
        op = '<=' if minimum else '>='
        while low < high:
            mid = (low + high + int(not minimum)) // 2

            def satisfies(out):
                n = len(out['observations'][signal])
                return out['result'] == value and (n <= mid if minimum else n >= mid)

            sample = self.ask(f'{test} && reads({signal}) {op} {mid}', satisfies)
            if sample is None:
                if minimum:
                    low = mid + 1
                else:
                    high = mid - 1
            else:
                best = sample
                if minimum:
                    high = count(best)
                else:
                    low = count(best)
        if not low == high == count(best):
            raise Inconclusive('read bounds disagree with the replayed witness')
        return dict(reads=low, witness=best)


def analyze(source, module, name, *, codes=(), signals=(), rust=False, budget_ms=120000):
    if budget_ms < 0:
        raise ValueError('analysis time budget must be nonnegative')
    proc = module.exports[name]
    graph = module.graphs[name]
    values = candidates(proc, graph, codes)
    available = [t.s for t, ty in proc.params if ty.kind == 'signal']
    if set(signals) - set(available):
        raise ValueError('--signal expects a signal parameter of the selected procedure')
    selected = list(dict.fromkeys(signals or available))
    limits = Counter(
        inst.resource
        for block in graph.blocks
        for inst in block.instructions
        if isinstance(inst, Compute) and inst.op == 'acquire'
    )
    result = numeric_result(proc)
    search = Search(source, module, name, rust, budget_ms)
    rows = []
    for n in values:
        label = proc.returns.label(n) if proc.returns and not signed(proc.returns) else None
        if label and module.package:
            label = module.package.display(label)
        rows.append(dict(code=n, label=label, status='UNKNOWN'))
    other = dict(status='UNKNOWN')
    report = dict(
        format='aid.outcomes',
        version=1,
        procedure=module.source_name(name),
        target=module.target,
        source_sha256=digest(source),
        signals=selected,
        results=rows,
        other=other,
        witnesses=search.examples,
        probes=search.requests,
        budget_ms=budget_ms,
        status='UNKNOWN',
    )

    def term(n):
        return f'{result} == {str(n).lower()}'

    # Even an automatically discovered set is checked for missing results.
    try:
        outside = search.ask(
            f'!({alternatives([term(n) for n in values])})', lambda out: out['result'] not in values
        )
        if outside is None:
            other['status'] = 'unreachable'
        else:
            other.update(status='reachable', witness=outside)
    except Inconclusive as ex:
        other['reason'] = str(ex)
        report['reason'] = str(ex)
    for row in rows:
        try:
            n = row['code']
            found = search.ask(term(n), lambda out: out['result'] == n)
            if found is None:
                row['status'] = 'unreachable'
                continue
            row.update(
                status='reachable', witness=found, signals={s: {'status': 'UNKNOWN'} for s in selected}
            )
            for signal in selected:
                group = row['signals'][signal]
                # The verified graph is acyclic and scalar helpers cannot
                # acquire. Static site count is a safe upper search bound.
                for side in ('min', 'max'):
                    group[side] = search.extremum(n, term(n), signal, limits[signal], found, side == 'min')
                group['status'] = 'complete'
            if len(selected) == 1:
                row['witness'] = row['signals'][selected[0]]['min']['witness']
        except Inconclusive as ex:
            # Preserve a replayed reachability witness even when a bound
            # is inconclusive. Keep checking independent result codes.
            row['reason'] = str(ex)
            report.setdefault('reason', str(ex))
    if 'reason' not in report:
        report['status'] = 'complete'
    report['elapsed_ns'] = monotonic_ns() - search.start
    return report
