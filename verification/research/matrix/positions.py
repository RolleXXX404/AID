"""A second representation of actual dynamic GEP expressions, independent of lane data."""

from __future__ import annotations

from dataclasses import dataclass
from time import perf_counter_ns

import solver_bridge
from .agreement import Rejected
from .ir import need
from .proof import Proof, bv, equal, joint


@dataclass(frozen=True)
class Affine:
    scale: int
    bias: int
    term: str


def solve(lines, labels, words):
    """Keep the nonempty geometry check and the complete row queries."""
    program = '\n'.join(lines) + '\n'
    mode = 'simplify'
    check = solver_bridge.strategy(program, mode)
    seen = []
    start = perf_counter_ns()
    try:
        witness = solver_bridge.solve(program, len(labels), words, mode=mode, timings=seen)
    except solver_bridge.SolverError as error:
        raise Rejected('M13', f'inconclusive physical address proof: {error}') from error
    elapsed = perf_counter_ns() - start
    if witness is not None:
        index, model = witness
        raise Rejected(
            'M11', f'bad address at {labels[index]}', witness={k: str(v) for k, v in model.items()}
        )
    if [r['status'] for r in seen] != ['sat'] + ['unsat'] * len(labels):
        raise Rejected('M13', 'incomplete physical proof transcript')
    script = program + ''.join(
        f'(push 1)\n(assert (not claim{i}))\n{check}\n(pop 1)\n' for i in range(len(labels))
    )
    return Proof(script, tuple(labels), elapsed)


class Positions:
    """A load is allowed only if its byte address denotes one unique logical coordinate.

    The domain is the full range of pitches compatible with a signed, byte
    addressable window span. Arithmetic on the coefficients uses unbounded
    host integers. A separate QF_BV path retains the original operations.
    """

    def __init__(self, window, bits):
        self.window = window
        self.bits = bits
        self.size = window.width // 8
        self.limit = window.maximum_pitch(bits)
        self.signed = (1 << (bits - 1)) - 1
        self.pitch = Affine(1, 0, 'pitch')
        self.used = {}
        self.lines = [
            '(set-logic QF_BV)',
            f'(set-option :timeout {solver_bridge.TIMEOUT_MS})',
            f'(declare-const pitch (_ BitVec {bits}))',
            f'(assert (bvuge pitch {bv(window.columns, bits)}))',
            f'(assert (bvule pitch {bv(self.limit, bits)}))',
            '(check-sat)',
        ]

    def literal(self, n):
        need(type(n) is int and 0 <= n <= self.signed, 'out-of-range address literal')
        return Affine(0, n, bv(n, self.bits))

    def define(self, scale, bias, term):
        need(
            0 <= scale and 0 <= bias and scale * self.limit + bias <= self.signed,
            'unsupported wrap or signed address overflow',
        )
        name = f'offset{len(self.lines)}'
        self.lines.append(f'(define-fun {name} () (_ BitVec {self.bits}) {term})')
        return Affine(scale, bias, name)

    def arithmetic(self, op, x, y):
        if op == 'mul':
            need(not x.scale or not y.scale, 'nonlinear pitch expression')
            scale = x.scale * y.bias + y.scale * x.bias
            bias = x.bias * y.bias
            code = 'bvmul'
        elif op in ('add', 'or disjoint'):
            if op == 'or disjoint':
                need(
                    not y.scale and not x.bias & y.bias and x.scale % (1 << y.bias.bit_length()) == 0,
                    'unproven disjoint address bits',
                )
            scale, bias = x.scale + y.scale, x.bias + y.bias
            code = 'bvadd' if op == 'add' else 'bvor'
        elif op == 'shl':
            need(not y.scale and y.bias < self.bits, 'invalid address shift')
            scale, bias = x.scale << y.bias, x.bias << y.bias
            code = 'bvshl'
        elif op in ('lshr', 'and'):
            need(not x.scale and not y.scale, 'non-affine axis selection')
            need(op != 'lshr' or y.bias < self.bits, 'invalid axis shift')
            scale = 0
            bias = x.bias >> y.bias if op == 'lshr' else x.bias & y.bias
            code = 'bvlshr' if op == 'lshr' else 'bvand'
        else:
            raise Rejected('M11', 'unsupported address arithmetic')
        return self.define(scale, bias, f'({code} {x.term} {y.term})')

    def address(self, base, index, size):
        inc = self.arithmetic('mul', index, self.literal(size))
        total = self.arithmetic('add', base, inc)
        # Compare both endpoints, since address and extent are affine. Allow
        # only addresses strictly inside the actual window extent.
        for pitch in (self.window.columns, self.limit):
            end = ((self.window.rows - 1) * pitch + self.window.columns) * self.size
            need(total.scale * pitch + total.bias < end, 'GEP outside the borrowed surface span')
        return total

    def load(self, offset):
        row, r = divmod(offset.scale, self.size)
        column, c = divmod(offset.bias, self.size)
        need(
            not r and not c and row < self.window.rows and column < self.window.columns,
            'misaligned load or a read outside the logical row',
        )
        index = row * self.window.columns + column
        need(index not in self.used, 'repeated input load')
        self.used[index] = offset.term
        return index

    def prove(self):
        shape = self.window
        need(self.used.keys() == set(range(shape.words)), 'missing input word')
        w = self.bits
        wide = w * 2
        pitch = f'((_ zero_extend {w}) pitch)'
        span = f'(bvadd (bvmul {bv(shape.rows - 1, wide)} {pitch}) {bv(shape.columns, wide)})'
        end = f'(bvmul {bv(self.size, wide)} {span})'
        lines = self.lines.copy()
        # load() proved 0<=row<R and 0<=col<C. At positive pitch the last
        # byte of every such lane lies below this double-width envelope.
        # Consequently equality of low w bits is exact for every *accepted*
        # layout. A larger ideal value cannot masquerade as a valid offset.
        labels = ['signed byte extent']
        lines.append(f'(define-fun claim0 () Bool (bvule {end} {bv(self.signed, wide)}))')
        for row in range(shape.rows):
            facts = []
            for col in range(shape.columns):
                i = row * shape.columns + col
                expected = f'(bvadd (bvmul {bv(row, w)} pitch) {bv(col, w)})'
                facts.append(equal(self.used[i], f'(bvmul {expected} {bv(self.size, w)})'))
            labels.append(f'physical row {row}')
            lines.append(f'(define-fun claim{row + 1} () Bool {joint(*facts)})')
        return solve(lines, labels, ['pitch'])


def geometry(window, bits):
    """Prove the slice admission lemma separately from the instruction sequence.

    'above' and 'below' are counts of complete words before and after the
    selected rows. Letting them vary independently includes the caller's
    y*pitch and (height-y-rows)*pitch, without assuming products can wrap.
    All sums and products below are evaluated in twice the pointer width.
    """
    need(bits in (32, 64) and window.rows >= 2, 'invalid surface proof')
    size = window.width // 8
    double = 2 * bits
    names = ['above', 'below', 'width', 'height', 'pitch', 'x', 'y', 'capacity', 'source', 'destination']
    lines = ['(set-logic QF_BV)', f'(set-option :timeout {solver_bridge.TIMEOUT_MS})']
    for name in names:
        lines.extend(
            [
                f'(declare-const {name} (_ BitVec {bits}))',
                f'(define-fun {name}_wide () (_ BitVec {double}) ((_ zero_extend {bits}) {name}))',
            ]
        )

    def k(n):
        return bv(n, double)

    def define(name, expression):
        lines.append(f'(define-fun {name} () (_ BitVec {double}) {expression})')

    def require(test):
        lines.append(f'(assert {test})')

    rows, cols = window.rows, window.columns
    define('rowspan', f'(bvmul pitch_wide {k(rows - 1)})')
    define('surface', '(bvadd above_wide rowspan below_wide width_wide)')
    define('origin', '(bvadd above_wide x_wide)')
    define('end', f'(bvadd origin rowspan {k(cols)})')
    define('top', f'(bvadd source_wide (bvmul origin {k(size)}))')
    define('stop', f'(bvadd source_wide (bvmul end {k(size)}))')
    define('src_end', f'(bvadd source_wide (bvmul capacity_wide {k(size)}))')
    define('dst_end', f'(bvadd destination_wide {k(size * window.words)})')
    # The checked subtraction guards admit exactly these nonnegative
    # margins. Keep the end of the last row separate from the allocation.
    define('overhang', f'(bvadd below_wide (bvsub width_wide (bvadd x_wide {k(cols)})))')
    require(f'(bvuge width_wide {k(cols)})')
    require(f'(bvuge height_wide {k(rows)})')
    require('(bvuge pitch_wide width_wide)')
    require(f'(bvule x_wide (bvsub width_wide {k(cols)}))')
    require(f'(bvule y_wide (bvsub height_wide {k(rows)}))')
    require('(bvule surface capacity_wide)')
    require(f'(bvule capacity_wide {k(((1 << (bits - 1)) - 1) // size)})')
    for ptr in ('source_wide', 'destination_wide'):
        require(f'(= (bvand {ptr} {k(size - 1)}) {k(0)})')
    for end in ('src_end', 'dst_end'):
        require(f'(bvule {end} {k(1 << bits)})')
    require('(or (bvule src_end destination_wide) (bvule dst_end source_wide))')
    lines.append('(check-sat)')
    clauses = [
        (
            'coordinates',
            f'(and (bvule (bvadd x_wide {k(cols)}) width_wide) '
            f'(bvule (bvadd y_wide {k(rows)}) height_wide))',
        ),
        ('pitch', f'(and (bvuge pitch_wide {k(cols)}) (bvule pitch_wide {k(window.maximum_pitch(bits))}))'),
        (
            'last row',
            f'(and (bvsge overhang {k(0)}) (= surface (bvadd end overhang)) '
            f'(bvsgt (bvsub end origin) {k(0)}))',
        ),
        (
            'address',
            f'(and (bvsge (bvsub top source_wide) {k(0)}) (bvsgt (bvsub stop top) {k(0)}) '
            f'(= (bvsub src_end stop) (bvmul (bvadd overhang (bvsub capacity_wide surface)) {k(size)})) '
            f'(= (bvand top {k(size - 1)}) {k(0)}))',
        ),
        (
            'exclusive destination',
            '(=> (and (bvule source_wide top) (bvule stop src_end)) '
            '(or (bvule stop destination_wide) (bvule dst_end top)))',
        ),
    ]
    for i, (_, expression) in enumerate(clauses):
        lines.append(f'(define-fun claim{i} () Bool {expression})')
    return solve(lines, [key for key, _ in clauses], names)


def coordinates(window, bits, lib):
    """Connect the caller's row coordinates with the nonnegative geometry margins.

    These polynomial identities hold even modulo 2^(2*bits). On admitted
    surfaces y+row < height and x+column < width <= pitch, so every physical
    index is strictly below height*pitch and fits at this double width.
    """
    from verification.vector.equivalence import run

    need(bits in (32, 64) and window.rows >= 2, 'invalid coordinate width')
    w = 2 * bits
    variables = ('x', 'y', 'p', 'h', 'width', 'row', 'column')
    lines = ['(set-logic QF_BV)', f'(set-option :timeout {solver_bridge.TIMEOUT_MS})']
    lines.extend(f'(declare-const {name} (_ BitVec {w}))' for name in variables)
    first = '(bvmul y p)'
    gap = f'(bvmul (bvsub (bvsub h y) {bv(window.rows, w)}) p)'
    middle = f'(bvmul {bv(window.rows - 1, w)} p)'
    extent = f'(bvadd (bvmul (bvsub h {bv(1, w)}) p) width)'
    folded = f'(bvadd {first} {middle} {gap} width)'
    physical = '(bvadd (bvmul (bvadd y row) p) x column)'
    projected = f'(bvadd {first} x (bvmul row p) column)'
    formula = joint(equal(extent, folded), equal(physical, projected))
    lines.extend(
        [
            f'(assert (not {formula}))',
            '(check-sat-using (then (using-params simplify :som true :bv-sort-ac true) qfbv))',
        ]
    )
    script = '\n'.join(lines) + '\n'
    try:
        elapsed = run(lib, script)
    except ValueError as ex:
        raise Rejected('M13', f'coordinate identities not proved: {ex}') from ex
    return Proof(script, ('origin and surface extent',), elapsed)
