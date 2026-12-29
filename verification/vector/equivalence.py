"""Independent, fail-closed checks of the optimized IR of specific vector fixtures.

The interpreter consumes LLVM 19 text, without importing the compiler or the
matcher. It admits only the straight-line integer instructions exercised here.
A homogeneous min/max tree is checked by its leaves plus separate algebraic
lemmas. Nothing in this module is used to compile a program.
"""

from dataclasses import dataclass
import re
from time import perf_counter_ns

from objectinfo import require
from verification.proof import z3_api

# Word size, memory extents in words, optional final scalar argument, writable base.
SHAPES = {
    'mix8': (32, (8, 8, 8), True, 0),
    'bias7': (64, (7,), True, 0),
    'prefix16': (32, (16,), False, 0),
    'peak31': (32, (31,), False, None),
    'floor13': (64, (13,), False, None),
    'scaled24': (32, (25,), False, None),
    'priority16': (32, (16,), False, None),
    'aid_pick': (32, (16,), False, None),
}
TYPE = r'(?:i(?:1|16|32|64)|<\d+ x i(?:1|16|32|64)>)'
REG = r'%[a-zA-Z0-9.]+'
VALUE = rf'(?:{REG}|-?\d+|zeroinitializer|<[^<>]+>)'


def bv(n, w):
    return f'(_ bv{int(n) % (1 << w)} {w})'


def dimensions(text):
    if text.startswith('<'):
        n, w = text[1:-1].split(' x i')
        return int(n), int(w)
    return 1, int(text[1:])


def run(lib, query, expected='unsat'):
    config = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)
    try:
        start = perf_counter_ns()
        answer = lib.Z3_eval_smtlib2_string(ctx, query.encode('ascii')).decode().strip()
        elapsed = perf_counter_ns() - start
        require(answer == expected, f'expected {expected}, got {answer}')
        return elapsed
    finally:
        lib.Z3_del_context(ctx)


class Query:
    def __init__(self):
        self.lines = ['(set-logic QF_BV)', '(set-option :timeout 5000)']
        self.failures = []

    def input(self, name, width):
        self.lines.append(f'(declare-const {name} (_ BitVec {width}))')
        return name

    def term(self, value, width):
        name = f't{len(self.lines)}'
        self.lines.append(f'(define-fun {name} () (_ BitVec {width}) {value})')
        return name

    def equal(self, a, b):
        self.failures.append(f'(distinct {a} {b})')

    def query(self):
        require(self.failures, 'no obligations')
        return '\n'.join([*self.lines, '(assert (or ' + ' '.join(self.failures) + '))', '(check-sat)', ''])


def lemma(width, kind):
    q = Query()
    for name in ('a', 'b', 'c'):
        q.input(name, width)
    q.lines.append('(declare-const enabled Bool)')
    identity = bv(0 if kind == 'umax' else -1, width)
    relation = 'bvugt' if kind == 'umax' else 'bvult'
    tie = 'bvuge' if kind == 'umax' else 'bvule'

    def merge(a, b):
        return f'(ite ({relation} {a} {b}) {a} {b})'

    q.equal(merge('a', 'b'), merge('b', 'a'))
    q.equal(merge('a', merge('b', 'c')), merge(merge('a', 'b'), 'c'))
    q.equal(merge('a', identity), 'a')
    for cmp in (relation, tie):
        q.equal(f'(ite (and enabled ({cmp} b a)) b a)', merge('a', f'(ite enabled b {identity})'))
    return q.query()


@dataclass(frozen=True)
class Partial:
    count: int
    width: int
    lane0: str


@dataclass(frozen=True)
class Fold:
    kind: str
    leaves: tuple[str, ...]


class Interpreter(Query):
    def __init__(self, name):
        super().__init__()
        self.name = name
        self.width, sizes, parameter, self.writable = SHAPES[name]
        self.ptr = {f'%p{i}': (i, 0) for i in range(len(sizes))}
        self.initial = [
            [self.input(f'x{base}_{i}', self.width) for i in range(n)] for base, n in enumerate(sizes)
        ]
        self.memory = [list(row) for row in self.initial]
        self.registers = {}
        if parameter:
            self.registers[f'%p{len(sizes)}'] = (self.input('k', self.width),)

    def values(self, raw, n, w):
        if raw.startswith('%'):
            result = self.registers[raw]
            require(isinstance(result, tuple) and len(result) == n, 'unexpected lane count')
            return result
        if raw == 'zeroinitializer':
            return (bv(0, w),) * n
        if raw.startswith('<'):
            items = raw[1:-1].split(', ')
            require(len(items) == n and all(v.startswith(f'i{w} ') for v in items), 'bad lane literals')
            return tuple(bv(v.split()[1], w) for v in items)
        require(n == 1, 'scalar literal for vector')
        return (bv(raw, w),)

    def arithmetic(self, opcode, flags, a, b, w):
        expr = f'(bv{opcode} {a} {b})'
        if opcode in ('shl', 'lshr'):
            self.failures.append(f'(bvuge {b} {bv(w, w)})')
        for flag in flags:
            if flag == 'disjoint':
                require(opcode == 'or', 'wrong disjoint opcode')
                self.equal(f'(bvand {a} {b})', bv(0, w))
            else:
                require(opcode in ('add', 'sub', 'mul', 'shl') and flag in ('nuw', 'nsw'), 'bad wrap flag')
                extend = 'sign_extend' if flag == 'nsw' else 'zero_extend'

                def wide(value):
                    return f'((_ {extend} {w}) {value})'

                self.equal(wide(expr), f'(bv{opcode} {wide(a)} {wide(b)})')
        return self.term(expr, w)

    def access(self, kind, raw, ptr, alignment):
        n, w = dimensions(kind)
        base, start = self.ptr[ptr]
        data = self.memory[base]
        if w == 16 and self.width == 32 and raw is None:
            require(
                n % 2 == 0 and int(alignment) == 4 and 0 <= start and start + n // 2 <= len(data),
                'invalid halfword load',
            )
            # The ABI is little-endian. Split each symbolic input, independently
            # of the two shuffle masks and independently of the optimizer.
            return tuple(
                self.term(f'((_ extract {lo + 15} {lo}) {word})', 16)
                for word in data[start : start + n // 2]
                for lo in (0, 16)
            )
        require(
            w == self.width and int(alignment) == w // 8 and 0 <= start and start + n <= len(data),
            'invalid width, alignment or access extent',
        )
        if raw is None:
            return tuple(data[start : start + n])
        require(base == self.writable, 'write to immutable input')
        data[start : start + n] = self.values(raw, n, w)

    def fold_inputs(self, kind, *items):
        parts = []
        for item in items:
            if isinstance(item, Fold):
                require(item.kind == kind, 'mixed reduction')
                parts.extend(item.leaves)
            else:
                parts.append(item)
        return Fold(kind, tuple(parts))

    def instruction(self, rhs):
        if m := re.fullmatch(
            rf'shufflevector <(\d+) x i16> ({REG}), <\1 x i16> poison, '
            rf'<(\d+) x i32> <(i32 \d+(?:, i32 \d+)*)>',
            rhs,
        ):
            source = self.values(m[2], int(m[1]), 16)
            mask = [int(i[4:]) for i in m[4].split(', ')]
            require(len(mask) == int(m[3]) and all(i < len(source) for i in mask), 'invalid shuffle lane')
            return tuple(source[i] for i in mask)
        if m := re.fullmatch(rf'zext (nneg )?<(\d+) x i16> ({REG}) to <\2 x i32>', rhs):
            source = self.values(m[3], int(m[2]), 16)
            if m[1]:
                for part in source:
                    self.failures.append(f'(bvslt {part} {bv(0, 16)})')
            return tuple(self.term(f'((_ zero_extend 16) {part})', 32) for part in source)
        if m := re.fullmatch(rf'load ({TYPE}), ptr ({REG}), align (\d+)', rhs):
            return self.access(m[1], None, m[2], m[3])
        if m := re.fullmatch(rf'insertelement (<\d+ x i\d+>) poison, i(\d+) ({REG}), i(?:32|64) 0', rhs):
            n, w = dimensions(m[1])
            require(w == int(m[2]), 'bad inserted element width')
            # Only a full splat of lane zero may consume this partial vector.
            return Partial(n, w, self.values(m[3], 1, w)[0])
        if m := re.fullmatch(
            rf'shufflevector ({TYPE}) ({REG}), \1 poison, <(\d+) x i32> zeroinitializer', rhs
        ):
            src = self.registers[m[2]]
            require(
                isinstance(src, Partial)
                and (src.count, src.width) == dimensions(m[1])
                and src.count == int(m[3]),
                'bad splat',
            )
            return (src.lane0,) * src.count
        if m := re.fullmatch(
            rf'(add|sub|mul|shl|lshr|and|or|xor) ((?:(?:nuw|nsw|disjoint) )*)'
            rf'({TYPE}) ({VALUE}), ({VALUE})',
            rhs,
        ):
            n, w = dimensions(m[3])
            a, b = (self.values(k, n, w) for k in (m[4], m[5]))
            return tuple(self.arithmetic(m[1], m[2].split(), x, y, w) for x, y in zip(a, b, strict=True))
        if m := re.fullmatch(rf'icmp (eq|ne|[su](?:lt|le|gt|ge)) ({TYPE}) ({VALUE}), ({VALUE})', rhs):
            n, w = dimensions(m[2])
            a, b = (self.values(k, n, w) for k in (m[3], m[4]))
            cmp = {'eq': '=', 'ne': 'distinct'}.get(m[1], 'bv' + m[1])
            return tuple(self.term(f'(ite ({cmp} {x} {y}) #b1 #b0)', 1) for x, y in zip(a, b, strict=True))
        if m := re.fullmatch(rf'select ({TYPE}) ({REG}), ({TYPE}) ({VALUE}), \3 ({VALUE})', rhs):
            n, w = dimensions(m[3])
            require(dimensions(m[1]) == (n, 1), 'bad predicate width')
            mask = self.values(m[2], n, 1)
            a, b = (self.values(k, n, w) for k in (m[4], m[5]))
            return tuple(
                self.term(f'(ite (= {g} #b1) {x} {y})', w) for g, x, y in zip(mask, a, b, strict=True)
            )
        if m := re.fullmatch(
            rf'tail call i(\d+) @llvm\.vector\.reduce\.(umax|umin|smax)\.v(\d+)i\1\(<\3 x i\1> ({REG})\)',
            rhs,
        ):
            require(int(m[1]) == self.width, 'reduction width')
            leaves = self.values(m[4], int(m[3]), self.width)
            if m[2] == 'smax':
                # Check the final operands, independently of the compiler's
                # bit-count analysis. The induction step is in algebra().
                require(self.width == 32, 'unexpected signed width')
                self.failures.extend(f'(bvslt {x} {bv(0, 32)})' for x in leaves)
                return Fold('umax', leaves)
            return Fold(m[2], leaves)
        if m := re.fullmatch(
            rf'tail call i(\d+) @llvm\.(umax|umin)\.i\1\(i\1 ({VALUE}), i\1 ({VALUE})\)', rhs
        ):
            require(int(m[1]) == self.width, 'combine width')

            def item(raw):
                value = self.registers.get(raw)
                return value if isinstance(value, Fold) else self.values(raw, 1, self.width)[0]

            return self.fold_inputs(m[2], item(m[3]), item(m[4]))
        raise ValueError(f'unsupported optimized instruction: {rhs}')

    def interpret(self, ir):
        matches = re.findall(
            rf'^define [^@\n]*@{self.name}\([^\n]*\{{\n([^\n]+)\n(.*?)^\}}', ir, re.S | re.M
        )
        require(len(matches) == 1, f'missing or duplicate {self.name}')
        [(entry, body)] = matches
        require(entry in ('entry:', 'aid.reduce:'), 'unknown entry')
        lines = body.strip().splitlines()
        final = lines.pop().strip()
        for line in lines:
            line = line.strip()
            if m := re.fullmatch(rf'store ({TYPE}) ({VALUE}), ptr ({REG}), align (\d+)', line):
                self.access(*m.groups())
                continue
            reg, operation = line.split(' = ', 1)
            require(
                re.fullmatch(REG, reg) and reg not in self.ptr and reg not in self.registers, 'bad register'
            )
            if m := re.fullmatch(rf'getelementptr i8, ptr ({REG}), i(?:32|64) (\d+)', operation):
                base, start = self.ptr[m[1]]
                step, rem = divmod(int(m[2]), self.width // 8)
                require(not rem and start + step < len(self.memory[base]), 'bad word offset')
                self.ptr[reg] = (base, start + step)
            else:
                self.registers[reg] = self.instruction(operation)
        end = re.fullmatch(rf'ret i(\d+) ({REG}|\d+)', final)
        require(end and int(end[1]) == (64 if self.name == 'floor13' else 32), 'wrong return type')
        result = self.registers.get(end[2])
        if isinstance(result, Fold):
            self.check_fold(result)
        else:
            self.check_transform(self.values(end[2], 1, int(end[1]))[0])
        return self.query()

    def check_transform(self, result):
        output = self.memory[0]
        if self.name == 'mix8':
            self.equal(result, bv(8, 32))
            for i, (a, b) in enumerate(zip(*self.initial[1:], strict=True)):
                self.equal(output[i], f'(bvxor (bvadd {a} {b}) k)')
        elif self.name == 'bias7':
            self.equal(result, bv(7, 32))
            for cell, old in zip(output, self.initial[0], strict=True):
                self.equal(cell, f'(bvadd {old} k)')
        elif self.name == 'prefix16':
            running = bv(0, 32)
            for cell, old in zip(output, self.initial[0], strict=True):
                running = self.term(f'(bvadd {running} {old})', 32)
                self.equal(cell, running)
            self.equal(result, running)
        else:
            raise ValueError('missing final reduction')

    def check_fold(self, actual):
        expected = []
        words = self.initial[0]
        if self.name == 'peak31':
            for i, x in enumerate(words):
                index = bv(i, 32)
                v = f'(bvand {x} #x000003ff)'
                active = (
                    f'(and (bvuge {v} #x00000002) (bvule {v} #x000000c4) (= ((_ extract 12 12) {x}) #b0))'
                )
                score = f'(bvadd (bvshl (bvmul {v} #x00000043) #x00000005) {index})'
                expected.append(f'(ite {active} {score} #x00000000)')
            expected.append(bv(123, 32))
        elif self.name == 'floor13':
            for i, x in enumerate(words[1:], 1):
                item = f'(bvxor (bvadd {x} {bv(i, 64)}) {bv(53, 64)})'
                expected.append(f'(ite (= ((_ extract 1 1) {x}) #b1) {item} {bv(-1, 64)})')
            expected.append(bv(-201, 64))
        elif self.name in ('scaled24', 'priority16'):
            scaled = self.name == 'scaled24'
            for i, x in enumerate(words[1:] if scaled else words):
                factor = f'((_ zero_extend 26) ((_ extract 21 16) {x}))'
                value = f'((_ zero_extend 16) ((_ extract 15 0) {x}))'
                if scaled:
                    expected.append(f'(bvshl (bvmul {factor} {value}) {bv(6, 32)})')
                else:
                    expected.append(f'(bvadd (bvmul {factor} {value}) {bv((i % 2) << 31, 32)})')
            if scaled:
                expected.append(bv(100, 32))
        elif self.name == 'aid_pick':
            for i, x in enumerate(words):
                units = f'((_ zero_extend 16) ((_ extract 15 0) {x}))'
                weight = f'(bvadd ((_ zero_extend 24) ((_ extract 23 16) {x})) {bv(1, 32)})'
                active = f'(and (= ((_ extract 31 31) {x}) #b0) (bvuge {units} {bv(1, 32)}) (bvule {units} {bv(64, 32)}))'
                item = f'(bvadd (bvshl (bvmul {units} {weight}) {bv(4, 32)}) {bv(i, 32)})'
                expected.append(f'(ite {active} {item} {bv(0, 32)})')
            # The zero seed of this maximum is its identity, checked by lemma().
        else:
            raise ValueError('unexpected final reduction')
        require(actual.kind == ('umin' if self.name == 'floor13' else 'umax'), 'wrong reduction operator')
        require(len(actual.leaves) == len(expected), 'wrong number of folded inputs')
        for a, b in zip(actual.leaves, expected, strict=True):
            self.equal(a, b)


def algebra():
    solver = z3_api()
    results = {}
    for width in (32, 64):
        for kind in ('umin', 'umax'):
            query = lemma(width, kind)
            results[f'{kind}{width}'] = (len(query), run(solver, query))
    q = Query()
    for symbol in ('a', 'b', 'k'):
        q.input(symbol, 32)
    low = '((_ zero_extend 16) ((_ extract 15 0) a))'
    high = '((_ zero_extend 16) ((_ extract 31 16) a))'
    q.equal(f'(bvor {low} (bvshl {high} {bv(16, 32)}))', 'a')
    # This identity also holds for the total SMT operation at k >= 32.
    # The LLVM matcher separately rejects every shift outside 0..31.
    q.equal('(bvshl (bvmul a b) k)', '(bvmul a (bvshl b k))')
    query = q.query()
    results['split32'] = (len(query), run(solver, query))
    q = Query()
    for symbol in ('a', 'b'):
        q.input(symbol, 32)
        q.lines.append(f'(assert (bvsge {symbol} {bv(0, 32)}))')
    signed = '(ite (bvsgt a b) a b)'
    q.equal(signed, '(ite (bvugt a b) a b)')
    q.failures.append(f'(bvslt {signed} {bv(0, 32)})')
    query = q.query()
    results['positive_max32'] = (len(query), run(solver, query))
    return results


def audit(ir, names):
    solver = z3_api()
    results = {}
    for name in names:
        query = Interpreter(name).interpret(ir)
        results[name] = (len(query), run(solver, query))
    return results
