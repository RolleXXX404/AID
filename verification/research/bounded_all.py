#!/usr/bin/env python3
"""P2 research only. Compare explicit clauses, index expansion and site expansion.

No changes to AID syntax, executable lowering, the ABI or checked-build policy.
The required predicate and ceiling come from a separate author-supplied rule.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from check import compile_source
from postcheck import Obligations, Value, both, word, OPERATORS, LOGIC
from syntax import AidError, Parser, Node, Token
import solver_bridge

LIMITS = (1, 4, 16, 64, 256)
MODES = ('separate', 'indices', 'sites', 'suffix')


@dataclass(frozen=True)
class Rule:
    signal: str
    ceiling: int
    predicate: str
    lo: int = 0
    drop_last: bool = True
    guarded: bool = True

    def expression(self, width):
        if not (type(self.ceiling) is int and type(self.lo) is int and 0 <= self.lo <= self.ceiling <= 256):
            raise ValueError('require explicit bounds 0 <= lo <= ceiling <= 256')
        if type(self.drop_last) is not bool or type(self.guarded) is not bool:
            raise ValueError('expected boolean settings')
        # Reuse the production parser only for an ordinary pure scalar formula.
        code = f'proc rule(v:u{width},i:u{width})->u32 uses[] ensures [{self.predicate}] {{return 0;}}'
        (proc,) = Parser(code).module()
        (expr,) = proc.ensures
        pending = [expr]
        while pending:
            n = pending.pop()
            if n.op == 'name' and n.t.s in ('v', 'i') or n.op == 'lit':
                continue
            if n.op not in (*LOGIC, '!', 'bits') and n.op.rstrip('%') not in OPERATORS:
                raise ValueError('predicate may only use v, i and pure scalar operations')
            pending.extend(child for child in n.args if isinstance(child, Node))
        return expr


def implies(condition, value):
    return Value(f'(=> {condition} {value.term})', 1, valid=f'(=> {condition} {value.valid})')


def conjunction(values):
    return Value(both(*(v.term for v in values)), 1, valid=both(*(v.valid for v in values)))


def lazy_all(proof, values):
    """Conjunction in increasing executed-index order, with a lazy right operand."""
    truth = valid = 'true'
    for v in values:
        valid = proof.share(both(valid, f'(=> {truth} {v.valid})'), 1)
        truth = proof.share(both(truth, v.term), 1)
    return Value(truth, 1, valid=valid)


def element(proof, predicate, v, i):
    previous = proof.bindings
    try:
        proof.bindings = {'v': v, 'i': i}
        return proof.expression(predicate, (1, None))
    finally:
        proof.bindings = previous


def expand(proof, rule, mode):
    if mode not in MODES:
        raise ValueError('unknown expansion')
    if rule.signal not in proof.params or proof.params[rule.signal][1].kind != 'signal':
        raise ValueError('not a signal parameter')
    token = Token(rule.signal, 1, 1)
    count = proof.history(token)
    w = count.width
    predicate = rule.expression(w)
    delta = int(rule.drop_last)
    upper = f'(bvsub {count.term} {word(delta, w)})' if delta else count.term
    end_defined = f'(bvuge {count.term} {word(delta, w)})' if delta else 'true'
    guard = f'(bvugt {count.term} {word(rule.lo + delta, w)})' if rule.guarded else 'true'
    coverage = Value(f'(bvule {count.term} {word(rule.ceiling, w)})', 1)
    entries = []
    if mode in ('sites', 'suffix'):
        later = 'false'
        for site in reversed(proof.reads):
            if site.signal != rule.signal:
                continue
            idx = Value(site.before, w)
            active = f'(= {site.active} #x00000001)'
            if mode == 'suffix':
                # On a reached site, its index is strictly below count-1
                # exactly when another site of this signal executes later.
                included = later if rule.drop_last else 'true'
                later = proof.share(f'(or {active} {later})', 1)
            else:
                included = f'(bvult {idx.term} {upper})'
            lower = f'(bvule {word(rule.lo, w)} {idx.term})' if rule.lo else 'true'
            inside = both(active, lower, included)
            entries.append(implies(inside, element(proof, predicate, Value(site.symbol, w), idx)))
        entries.reverse()
    else:
        for i in range(rule.lo, rule.ceiling - delta):
            idx = Value(word(i, w), w)
            sub = Node(token, 'lit', (i,))
            v = proof.history(token, sub)
            body = element(proof, predicate, v, idx)
            if mode == 'separate' and rule.guarded:
                # The original hand-written idiom, avoiding subtraction.
                inside = f'(bvugt {count.term} {word(i + delta, w)})'
            else:
                inside = f'(bvult {idx.term} {upper})'
            entries.append(implies(inside, body))
    # A range overrun is always an error. Empty ranges are true. Unused
    # elements cannot contribute undefined arithmetic, on either expansion.
    if not entries:
        # A vacuous range still has a statically checked predicate.
        element(proof, predicate, Value(word(0, w), w), Value(word(0, w), w))
    if mode == 'separate' and rule.guarded:
        return [coverage, *entries]
    all_values = lazy_all(proof, entries)
    ranged = replace(all_values, valid=both(end_defined, all_values.valid))
    return [coverage, implies(guard, ranged)]


def specimen(n):
    return f"""proc sample(s:signal<u32>)->u32 uses[acquire(s)]{{
        let mut x:u32=0;
        do {{x=acquire(s);}} when x>6 limit {n} exhausted return 7;
        return x+1;
    }}"""


def obligations(module, proc, rules, mode):
    p = module.exports[proc]
    if any(fn.internal for fn in module.procs.values()):
        raise ValueError('prototype does not import function summaries')
    if not rules:
        raise ValueError('supply at least one external rule')
    # Existing requirements always remain in the base formula. For a body
    # without clauses the explicit ceiling serves as its first obligation.
    if not p.ensures:
        signal = rules[0].signal
        if not any(t.s == signal and ty.kind == 'signal' for t, ty in p.params):
            raise ValueError('expected a signal')
        tok = Token(signal, 1, 1)
        condition = Node(tok, '<=', (Node(tok, 'reads', (tok,)), Node(tok, 'lit', (rules[0].ceiling,))))
        p = replace(p, ensures=(condition,))
        skip = True
    else:
        skip = False
    proof = Obligations(p, module.graphs[proc])
    for n, rule in enumerate(rules):
        terms = expand(proof, rule, mode)
        if not skip and mode != 'separate':
            # One author-supplied rule has one claim. Its explicit ceiling
            # remains an obligation, including on an otherwise empty range.
            terms = [conjunction(terms)]
        for term in terms[int(skip and n == 0) :]:
            proof.claim(proof.count, term)
            proof.count += 1
    return proof


def smt(proof, strategy='qfbv'):
    program = proof.program()
    check = solver_bridge.check_command(program) if strategy == 'compiler' else '(check-sat-using qfbv)'
    return program + ''.join(
        f'(push 1)\n(assert (not claim{i}))\n{check}\n(pop 1)\n' for i in range(proof.count)
    )


def solve(proof, query=None, budget=20):
    if query is None:
        query = smt(proof)
    try:
        child = subprocess.run(
            ['z3', '-in', '-smt2'], input=query, text=True, timeout=budget, capture_output=True
        )
    except subprocess.TimeoutExpired as ex:
        return dict(status='UNKNOWN', reason='wall time limit', replies=len((ex.stdout or b'').split()))
    replies = child.stdout.split()
    if (
        child.returncode
        or child.stderr
        or len(replies) != proof.count
        or any(v not in ('sat', 'unsat') for v in replies)
    ):
        return dict(status='UNKNOWN', reason='inconclusive solver response', replies=len(replies))
    if 'sat' not in replies:
        return dict(status='proved', replies=len(replies))
    i = replies.index('sat')
    names = [
        'coverage',
        'site',
        'ret',
        *(f'd{i}' for i in range(proof.count)),
        *(s.symbol for s in proof.reads),
        *(s.active for s in proof.reads),
    ]
    try:
        failed = solver_bridge.replay_claim(proof.program(), i, names)
    except solver_bridge.SolverError as ex:
        return dict(status='UNKNOWN', reason=str(ex))
    if failed is None or failed[0] != i:
        return dict(status='UNKNOWN', reason='failed clause could not be replayed')
    i, model = failed
    if model['coverage'] != 1:
        return dict(status='UNKNOWN', reason='invalid exit coverage')
    trace = [dict(signal=s.signal, value=str(model[s.symbol])) for s in proof.reads if model[s.active]]
    return dict(
        status='rejected', condition=i + 1, cause='false' if model[f'd{i}'] else 'undefined', trace=trace
    )


def evaluate(module, proc, rules, mode, strategy='qfbv', budget=20):
    started = time.perf_counter_ns()
    proof = obligations(module, proc, rules, mode)
    query = smt(proof, strategy)
    text = query.encode('ascii')
    built = time.perf_counter_ns()
    verdict = solve(proof, query, budget)
    end = time.perf_counter_ns()
    return dict(
        **verdict,
        mode=mode,
        bytes=len(text),
        queries=text.count(b'(check-sat'),
        sha256=sha256(text).hexdigest(),
        build_ns=built - started,
        solve_ns=end - built,
        total_ns=end - started,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('--proc', required=True)
    parser.add_argument('--rules', type=Path, required=True, help='explicit independent JSON array')
    parser.add_argument('--mode', choices=MODES, default='suffix')
    parser.add_argument('--strategy', choices=('qfbv', 'compiler'), default='qfbv')
    parser.add_argument('--smt2', type=Path, help='write a new SMT-LIB file')
    args = parser.parse_args()
    rules = [Rule(**row) for row in json.loads(args.rules.read_text())]
    module = compile_source(args.source.read_text(encoding='utf-8'))
    proof = obligations(module, module.resolve(args.proc), rules, args.mode)
    query = smt(proof, args.strategy)
    if args.smt2:
        with args.smt2.open('x', encoding='ascii') as out:
            out.write(query)
    result = solve(proof, query)
    print(
        json.dumps(
            dict(**result, queries=proof.count, bytes=len(query), rules=[asdict(r) for r in rules]),
            indent=2,
        )
    )
    return {'proved': 0, 'rejected': 1, 'UNKNOWN': 2}[result['status']]


if __name__ == '__main__':
    try:
        sys.exit(main())
    except AidError as err:
        print(f'{"UNKNOWN" if err.code == "E74" else "Rejected"}: {err}', file=sys.stderr)
        sys.exit(2 if err.code == 'E74' else 1)
    except solver_bridge.SolverError as err:
        print(f'UNKNOWN: {err}', file=sys.stderr)
        sys.exit(2)
    except (OSError, ValueError, TypeError, KeyError) as err:
        sys.exit(f'Invalid experiment: {err}')
