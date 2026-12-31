"""Reduce only a mutation witness that ordinary archive replay has confirmed."""

from casecheck import _sites, difference
from library.cases import normalize, shape, shrink
from mutation_model import (
    DifferentCallArguments,
    Inconclusive,
    WitnessMismatch,
    confirm_violation,
    logical_args,
    matches_model,
    paired,
)
from syntax import AidError
from tool_reports import same


def reduce_mutation(item, left, right, name, changed, error, budget):
    if type(budget) is not int or budget < 0:
        raise ValueError('expected a nonnegative shrink budget')
    kind = item['classification']
    if kind not in ('different', 'contract_rejected'):
        raise ValueError('this mutation has no confirmed input to reduce')
    contract = kind == 'contract_rejected'
    record = item['counterexamples']['python'] if contract else item['witness']
    proc = left.exports[name]
    sites = _sites(left, name)
    if right is not None:
        sites |= _sites(right, name)
    spec = shape(proc, sites, {})
    initial = normalize(spec, record['input'])
    if contract:
        example = item['frontends']['python']['counterexample']
    else:
        expected = difference(record['original'], record['mutant'], 'trace')
        if not expected:
            raise Inconclusive('the original observable difference is missing')

    def check(data):
        if not contract:
            trial = paired(left, right, name, data)
            actual = difference(trial['original'], trial['mutant'], 'trace')
            if not same(actual, expected) or trial['changed'] != record['changed']:
                return None
            if (
                proc.returns
                and proc.returns.kind in ('error', 'enum')
                and any(trial[k]['result'] != record[k]['result'] for k in ('original', 'mutant'))
            ):
                return None
            return dict(**trial, difference=actual)

        # Keep the original site, exit or call, condition, cause, family and
        # acquisition order. Only the concrete words can change. Addresses
        # of sparse buffer witnesses remain constrained to known cells.
        fault = AidError(error.token, error.code, error.message, error.notes)
        fault.counterexample = ex = dict(example)
        if error.code == 'E72':
            trial = paired(left, right, name, data)
            observed = trial['mutant']
            if (
                not matches_model(observed['result'], ex['result'], proc.returns)
                or observed['actions'] != ex['actions']
                or observed['acquire_order'] != ex.get('acquire_order', [])
            ):
                return None
            ex['observations'] = {
                k: [str(v) for v in values] for k, values in observed['observations'].items()
            }
        elif error.code == 'E76':
            # Do not execute a call that failed its precondition. The only
            # input history here is the prefix ending just before that call.
            actual = {
                t.s: [str(v) for v in value['reads']]
                for (t, ty), value in zip(proc.params, logical_args(proc, data), strict=True)
                if ty.kind == 'signal'
            }
            if any(
                len(values) != len(ex.get('observations', {}).get(k, [])) for k, values in actual.items()
            ):
                return None
            ex['observations'] = actual
            trial = dict(
                input=data,
                failed_call=ex['callee'],
                acquire_order=ex.get('acquire_order', []),
                observations=actual,
            )
        else:
            raise Inconclusive('no supported failure to reduce')
        try:
            stamp = confirm_violation(changed, left, name, fault, data)
        except DifferentCallArguments as different:
            # A SAT model provided new arguments. Pin them with the same
            # strict replay used for the archive, including completed calls.
            if error.code != 'E76':
                raise
            ex['arguments'] = different.arguments
            stamp = confirm_violation(changed, left, name, fault, data)
        if error.code == 'E76':
            trial['arguments'] = ex['arguments']
        return dict(
            **trial,
            code=error.code,
            condition=ex['condition'],
            cause=ex['cause'],
            location=[error.token.line, error.token.col],
            family=ex.get('family'),
            recheck=stamp,
        )

    def keep(candidate):
        try:
            return check(candidate) is not None
        except WitnessMismatch:
            return False
        except ValueError as exc:
            if str(exc).endswith('missing an acquire observation'):
                return False
            raise

    if check(initial) is None:
        raise Inconclusive('the normalized starting input no longer reproduces the failure')
    best, search = shrink(spec, initial, keep, budget)
    final = check(best)
    if final is None:
        raise Inconclusive('reduced witness did not reproduce')
    return dict(search=search, original_input=record['input'], reduced=final)
