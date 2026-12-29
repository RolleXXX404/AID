"""Translation validation against the finite law, in QF_BV.

Every declared row is an independent logical object. A borrowed input may
coincide with another borrowed input. An edited output must be exclusive.
No claim can depend on feasibility of a particular guard or sample input.
"""

from collections import defaultdict
from dataclasses import dataclass
from functools import reduce
from hashlib import sha256
from time import perf_counter_ns

import solver_bridge

from .agreement import Rejected


def bv(value, width):
    return f'(_ bv{int(value) % (1 << width)} {width})'


def joint(*terms):
    if not terms:
        return 'true'
    return terms[0] if len(terms) == 1 else f'(and {" ".join(terms)})'


def implies(guard, term):
    return f'(=> {guard} {term})'


def equal(a, b):
    return f'(= {a} {b})'


@dataclass(frozen=True)
class Proof:
    script: str
    clauses: tuple[str, ...]
    ns: int

    def summary(self):
        data = self.script.encode('ascii')
        return dict(
            logic='QF_BV',
            timeout_ms=solver_bridge.TIMEOUT_MS,
            status='unsat',
            claims=len(self.clauses),
            labels=list(self.clauses),
            bytes=len(data),
            sha256=sha256(data).hexdigest(),
        )


class Obligations:
    def __init__(self, spec):
        self.spec = spec
        self.lines = ['(set-logic QF_BV)', f'(set-option :timeout {solver_bridge.TIMEOUT_MS})']
        self.inputs = {}
        self.names = {}
        self.writes = defaultdict(list)
        self.returns = []
        self.safety = []
        self.reconverged = False
        self.literal_extrema = False
        self.claims = []
        for i, v in enumerate(spec.law.views.values()):
            for j in range(v.size):
                n = f'p{i}_{j}'
                self.inputs[v.name, j] = n
                self.names[n] = f'{v.name}[{j}]'
                self.lines.append(f'(declare-const {n} (_ BitVec {v.width}))')
        self.success, self.result = self.status()

    def define(self, width, text):
        name = f't{len(self.lines)}'
        sort = 'Bool' if width == 1 else f'(_ BitVec {width})'
        self.lines.append(f'(define-fun {name} () {sort} {text})')
        return name

    def status(self, law=None):
        law = self.spec.law if law is None else law
        width = law.status
        decisions = []
        success = []
        for block in law.guards:
            checks = []
            for name, op, n in block.checks:
                view = law.views[name]
                pred = 'bvule' if op == '<=' else 'bvuge'
                for j in range(view.size):
                    checks.append(f'({pred} {self.inputs[name, j]} {bv(n, view.width)})')
            tested = self.define(1, joint(*checks))
            decisions.append((tested, bv(block.code, width)))
            success.append(tested)
        result = bv(0, width)
        for test, code in reversed(decisions):
            result = self.define(width, f'(ite {test} {result} {code})')
        return self.define(1, joint(*success)), result

    def extremum(self, width, pred, x, y):
        # Unsigned min/max are commutative, including ties. Give the
        # literal the same position in both representations of a clamp.
        if y.startswith('(_ bv') and not x.startswith('(_ bv'):
            x, y = y, x
        if x.startswith('(_ bv') and not y.startswith('(_ bv'):
            self.literal_extrema = True
        return self.define(width, f'(ite ({pred} {x} {y}) {x} {y})')

    def value(self, term, width):
        if term.op == 'load':
            return self.inputs[term.data]
        if term.op == 'word':
            return bv(term.data, width)

        def combine(a, b):
            if term.op in ('min', 'max'):
                cmp = 'bvult' if term.op == 'min' else 'bvugt'
                return self.extremum(width, cmp, b, a)
            op = {'+': 'bvadd', '-': 'bvsub', '*': 'bvmul', 'sum': 'bvadd'}[term.op]
            return self.define(width, f'({op} {a} {b})')

        return reduce(combine, (self.value(v, width) for v in term.args))

    def obligation(self, label, text):
        index = len(self.claims)
        self.lines.extend([f'; {label}', f'(define-fun claim{index} () Bool {text})'])
        self.claims.append(label)

    def exactly(self, events, expected):
        seen = 'false'
        clauses = []
        for at, _ in events:
            if seen != 'false':
                clauses.append(f'(not (and {seen} {at}))')
            seen = self.define(1, f'(or {seen} {at})')
        return joint(*clauses, equal(seen, expected))

    def finish(self):
        self.obligation(
            'unique exit and exact status',
            joint(
                self.exactly(self.returns, 'true'),
                *(implies(on, equal(result, self.result)) for on, result in self.returns),
            ),
        )
        if self.safety:
            self.obligation('defined LLVM operations', joint(*self.safety))
        for cell in self.spec.cells:
            word = (cell.name, cell.index)
            width = self.spec.law.views[cell.name].width
            expect = self.value(cell.value, width)
            writes = self.writes.pop(word, [])
            # This also rules out a write followed by restoration on failure.
            once = self.exactly(writes, self.success)
            self.obligation(
                f'{self.names[self.inputs[word]]} count and value',
                joint(once, *(implies(at, equal(value, expect)) for at, value in writes)),
            )
        if self.writes:
            raise Rejected('M11', 'store outside the result domain')
        # Complementary edges guarded by products need Boolean simplification.
        # Keep the ordinary strategy for e.g. comparisons of unmodified inputs.
        if self.reconverged and any('(bvmul ' in line for line in self.lines):
            self.lines.append('; aid: scalar joins')
        elif self.literal_extrema and any('(bvmul ' in line for line in self.lines):
            self.lines.append('; aid: matrix clamped products')
        return '\n'.join(self.lines) + '\n'

    def prove(self):
        program = self.finish()
        count = len(self.claims)
        names = list(self.names)
        start = perf_counter_ns()
        try:
            failure = solver_bridge.solve(program, count, names)
        except solver_bridge.Unknown as ex:
            query = ex.index + 1 if ex.index is not None else None
            raise Rejected(
                'M13',
                f'unknown in matrix proof: {ex}',
                query=query,
                label=self.claims[query - 1] if query and 0 < query <= count else None,
                budget_ms=solver_bridge.TIMEOUT_MS,
                strategy=solver_bridge.check_command(program),
            ) from ex
        except solver_bridge.SolverError as ex:
            raise Rejected('M13', f'inconclusive matrix proof: {ex}') from ex
        elapsed = perf_counter_ns() - start
        if failure is not None:
            index, model = failure
            if self.claims[index].startswith(('transfer ', 'lossless ')):
                raise Rejected(
                    'M11',
                    f'unproved local arithmetic bound: {self.claims[index]}',
                    lemma={k: str(v) for k, v in model.items() if k.startswith('arg')},
                )
            if self.claims[index] == 'defined LLVM operations':
                raise Rejected(
                    'M11',
                    'path does not establish a required LLVM safety condition',
                    claim=index + 1,
                    witness={self.names[k]: str(v) for k, v in model.items() if not k.startswith('arg')},
                )
            raise Rejected(
                'M12',
                f'not equivalent: {self.claims[index]}',
                claim=index + 1,
                witness={self.names[k]: str(v) for k, v in model.items() if not k.startswith('arg')},
            )
        check = solver_bridge.check_command(program)
        script = program + ''.join(
            f'(push 1)\n(assert (not claim{i}))\n{check}\n(pop 1)\n' for i in range(count)
        )
        return Proof(script, tuple(self.claims), elapsed)
