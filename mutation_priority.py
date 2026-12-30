"""Reachability of simultaneous refusals on the source state before the first check."""

from __future__ import annotations

from itertools import combinations
import json

from flow import Branch, Checked, Compute, Finish
from model import _Activation, _invoke, CHECK, valid
from mutation_model import Executable, Inconclusive, arguments, paired, query_size
from postcheck import ARITH, both, defined
import solver_bridge


def predicates(module, name, checks):
    """Read a straight-line chain in the verified CFG. Later predicates have total operands.

    Only the *first* block needs to be reached. A failure prevents subsequent
    blocks from executing. Their straight-line, pure definitions can be used
    on the entry snapshot only because the generator checked independence.
    """
    proof = Executable(module, name)
    blocks = {b.label: b for b in module.graphs[name].blocks}
    by_token = {}
    for block in blocks.values():
        end = block.end
        if isinstance(end, (Branch, Checked)):
            by_token.setdefault((end.token.line, end.token.col), []).append(block)
    success = []
    entry = previous = actions = None
    for check in checks:
        matches = by_token.get((check['line'], check['column']), [])
        if len(matches) != 1:
            raise Inconclusive('cannot identify a unique priority check in the graph')
        block = matches[0]
        if entry is None:
            entry = 'reach_' + block.label
        elif block.label != previous or any(
            not isinstance(inst, Compute) or inst.op in ('acquire', 'call') for inst in block.instructions
        ):
            raise Inconclusive('priority tests do not form one straight-line chain')
        end = block.end
        if isinstance(end, Branch):
            term = proof.ref(end.condition)
            previous, failure = end.yes, end.no
        else:
            term = defined(ARITH[end.op], proof.ref(end.left), proof.ref(end.right), end.result.width, end.result.domain)
            previous, failure = end.success, end.failure
        exit = blocks[failure]
        if exit.instructions or not isinstance(exit.end, Finish) or exit.end.result.key != check['code']:
            raise Inconclusive('failure edge does not return the expected constant')
        decisions = exit.end.decisions()
        if actions is not None and actions != decisions:
            raise Inconclusive('inconsistent failure dispositions')
        actions = decisions
        success.append(term)
    return proof, entry, success


def evaluate(module, generator):
    """Complete scalar calls in the prefix in source order."""
    answer = None
    while True:
        try:
            target, args = generator.send(answer)
        except StopIteration as stop:
            return stop.value
        answer = _invoke(module, target, args)


def failed_tests(module, name, checks, args):
    """Cross-check even the skipped tests using the independent source evaluator."""
    if module.exports[name].workspaces:
        from workspaces import expand_args
        args = expand_args(module.exports[name],args)
    frame = _Activation(module, name, args)
    statements = frame.proc.body
    if evaluate(module, frame.block(statements[: checks[0]['first']])) is not None:
        raise Inconclusive('priority witness returned before the checks')
    failures = []
    for index, check in enumerate(checks, 1):
        bindings = statements[check['first'] : check['last']]
        if evaluate(module, frame.block(bindings)) is not None:
            raise Inconclusive('unexpected exit while evaluating pure bindings')
        st = statements[check['last']]
        if st.op == 'guard':
            passed = evaluate(module, frame.expr(st.args[0]))
        else:
            _, left, right, _, _ = st.args
            value = CHECK[st.t.s](evaluate(module, frame.expr(left)), evaluate(module, frame.expr(right)))
            passed = valid(value, module.widths[id(left)])
        if not passed:
            failures.append(index)
    return failures


def reproduce(left, right, name, site, failed, args):
    checks = site['checks']
    if failed_tests(left, name, checks, args) != failed:
        raise Inconclusive('priority witness did not reproduce the specified failures')
    pair = paired(left, right, name, args)
    first = next(i for i in site['order'] if i in failed)
    a, b = pair['original'], pair['mutant']
    if (
        a['result'] != checks[failed[0] - 1]['code']
        or b['result'] != checks[first - 1]['code']
        or set(pair['changed']) - {'events', 'result', 'variant'}
    ):
        raise Inconclusive('unexpected result, signal history or resource change during priority replay')
    return pair


def decode(proof, model):
    if model['coverage'] != 1:
        raise Inconclusive('invalid coverage for the simultaneous failure query')
    scalars = {label: proof.decode_word(key, model[key]) for key, label in proof.inputs.items()
               if key.startswith(('p', 'm'))}
    streams = {}
    for read in proof.reads:
        if model[read.active] not in (0, 1):
            raise Inconclusive('invalid activity flag')
        if model[read.active]:
            streams.setdefault(read.signal, []).append(model[read.symbol])
    return arguments(proof.proc, scalars, streams), streams


def conflicts(left, right, name, site, timeout, *, recorded=None):
    if type(timeout) is not int or not 1 <= timeout <= 5000:
        raise ValueError('invalid comparison timeout')
    checks = site['checks']
    if recorded is not None and len(recorded) != (1 << len(checks)) - len(checks) - 1:
        raise ValueError('incomplete priority conflict set')
    proof, entry, success = predicates(left, name, checks)
    names = [*proof.inputs, *(s.active for s in proof.reads), 'coverage', 'ret']
    base = proof.program().replace(
        f'(set-option :timeout {solver_bridge.TIMEOUT_MS})', f'(set-option :timeout {timeout})', 1
    )
    results = []
    for size in range(2, len(checks) + 1):
        for subset in combinations(range(1, len(checks) + 1), size):
            failed = list(subset)
            terms = [f'(not {term})' if i in failed else term for i, term in enumerate(success, 1)]
            condition = both(entry, *terms)
            # claim0 checks total and disjoint exits. Never interpret a failed
            # coverage obligation or an inconclusive solver as unreachability.
            program = base + f'(check-sat)\n(define-fun claim1 () Bool (not {condition}))\n'
            query = query_size(program, 1, first=0)
            answer = solver_bridge.solve(program, 2, names)
            row = dict(failed=failed, query=query)
            if answer is None:
                row['status'] = 'unreachable'
            else:
                index, model = answer
                if index != 1:
                    raise Inconclusive('unproved coverage for priority checks')
                args, streams = decode(proof, model)
                pair = reproduce(left, right, name, site, failed, args)
                out = pair['original']
                used = {k: v for k, v in out['observations'].items() if v}
                order = [s.signal for s in proof.reads if model[s.active]]
                if out['result'] != proof.decode_word('ret', model['ret']) or used != streams or out['acquire_order'] != order:
                    raise Inconclusive('priority model disagrees with the source interpreter')
                if recorded is not None:
                    # Fresh SAT choices can differ. Independently validate the
                    # reported input and both complete traces as well.
                    stored = recorded[len(results)]
                    if not isinstance(stored, dict) or stored.get('status') != 'reachable':
                        raise ValueError('priority conflict reachability changed')
                    witness = stored.get('witness')
                    if not isinstance(witness, dict) or not isinstance(witness.get('input'), list):
                        raise ValueError('missing priority input')
                    previous = witness['input']
                    pair = reproduce(left, right, name, site, failed, previous)
                row.update(status='reachable', witness=pair)
            results.append(row)
    if recorded is not None and json.dumps(results, sort_keys=True) != json.dumps(recorded, sort_keys=True):
        raise ValueError('priority conflicts changed')
    return results
