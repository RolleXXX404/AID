"""Independent interpreter for a small, acyclic subset of compiler-emitted LLVM 19 IR.

AID and LLVM have already verified the input. Reject unknown instructions,
access patterns, effects, attributes, poison uses and cyclic control flow.
Only the generated function is supported. Never take IR from a build directory.
"""

from collections import defaultdict, deque
from dataclasses import dataclass
import re

from .agreement import Rejected
from .proof import Obligations, bv, equal, implies, joint
from .ranges import Ranges

REG = r'%[\w.]+'
WORD = r'i(?:32|64)'
TYPE = rf'(?:i1|{WORD}|<\d+ x (?:{WORD}|i1)>)'
ATOM = rf'(?:{REG}|-?\d+|true|false)'
VALUE = rf'(?:{ATOM}|<[^<>]+>|zeroinitializer|poison)'
BR = re.compile(rf'br i1 ({ATOM}), label %([\w.]+), label %([\w.]+)')
JUMP = re.compile(r'br label %([\w.]+)')
RET = re.compile(rf'ret i(32|64) ({ATOM})')


def strided_form(lanes, width, *, variable=False):
    """Only LLVM 19 fixed vectors with a full, literal mask and full EVL."""
    typed = f'<{lanes} x i{width}> @llvm.experimental.vp.strided.load.v{lanes}i{width}.p0.i64'
    declaration = f'declare {typed}(ptr nocapture, i64, <{lanes} x i1>, i32) #1'
    mask = ', '.join(['i1 true'] * lanes)
    stride = rf'({REG})' if variable else r'([1-9][0-9]{0,18})'
    pattern = (
        re.escape(f'tail call {typed}(ptr align {width // 8} ')
        + rf'({REG}), i64 {stride}'
        + re.escape(f', <{lanes} x i1> <{mask}>, i32 {lanes})')
    )
    return declaration, (lanes, width, re.compile(pattern))


STRIDED_LOADS = dict(strided_form(n, w) for n, w in ((4, 32), (8, 32), (4, 64)))


def need(ok, message):
    if not ok:
        raise Rejected('M11', message)


def shape(ty):
    if ty[0] == 'i':
        return 1, int(ty[1:])
    count, bits = ty[1:-1].split(' x i')
    need(1 < int(count) <= 64, 'invalid lane count')
    return int(count), int(bits)


@dataclass(frozen=True)
class Address:
    name: str
    offset: int


@dataclass(frozen=True)
class Data:
    width: int
    words: tuple

    def live(self):
        need(None not in self.words, 'observable or unsupported poison')
        return self.words


def parse_header(line, law, target):
    m = re.fullmatch(
        rf'define (?:noundef )?(signext )?(?:range\(i(\d+) (-?\d+), (-?\d+)\) )?i(\d+) '
        rf'@{re.escape(law.name)}\(([^()]*)\)(?: local_unnamed_addr)?(?: #0)? \{{',
        line,
    )
    need(m and int(m[5]) == law.status, 'unexpected function or return type')
    need(bool(m[1]) == (law.status == 32 and target == 'riscv64'), 'unexpected return extension')
    args = m[6].split(', ')
    need(len(args) == len(law.views), 'wrong number of buffers')
    for i, (arg, view) in enumerate(zip(args, law.views.values(), strict=True)):
        parts = arg.split()
        allowed = {'nocapture', 'noundef', 'nonnull', 'readnone'}
        if view.mode == 'edit':
            allowed.update(('noalias', 'writeonly'))
        else:
            allowed.add('readonly')
        need(
            parts and parts[0] == 'ptr' and parts[-1] == f'%p{i}' and set(parts[1:-1]) <= allowed,
            f'unsupported parameter {arg}',
        )
    if m[2]:
        need(int(m[2]) == law.status, 'unexpected range width')
        return int(m[3]), int(m[4])
    return None


def blocks(ir, law, target, *, header=parse_header, loads=STRIDED_LOADS):
    lines = [line.partition(';')[0].strip() for line in ir.splitlines()]
    lines = [line for line in lines if line]
    body = {}
    active = finished = False
    label = None
    bounds = None
    for line in lines:
        if line.startswith('define '):
            need(not active and not finished, 'unexpected second definition')
            bounds = header(line, law, target)
            active = True
        elif line == '}':
            need(active, 'mismatched LLVM function boundary')
            active = False
            finished = True
        elif active:
            if re.fullmatch(r'[\w.]+:', line):
                label = line[:-1]
                need(label not in body, 'duplicate LLVM block')
                body[label] = []
            else:
                need(label, 'expected a block label')
                body[label].append(line)
        elif target == 'riscv64' and line in loads:
            continue
        elif not re.fullmatch(
            r'(?:source_filename|target datalayout|target triple) = "[^"]+"'
            rf'|declare {TYPE} @llvm\.u(?:min|max)\.(?:v\d+)?{WORD}\({TYPE}, {TYPE}\)(?: #\d+)?'
            rf'|declare {WORD} @llvm\.vector\.reduce\.(?:umin|umax|add)\.v\d+{WORD}\({TYPE}\)(?: #\d+)?'
            r'|attributes #\d+ = \{ (?:(?:mustprogress|nofree|norecurse|nosync|nounwind|willreturn|'
            r'nocallback|speculatable|memory\((?:argmem: (?:readwrite|write|read)|none)\)|'
            r'"no-jump-tables"="true") )+\}',
            line,
        ):
            raise Rejected('M11', f'unsupported LLVM declaration: {line[:128]}')
    need(finished and body and next(iter(body)) == 'entry', 'missing LLVM entry')
    children = {}
    parents = {k: set() for k in body}
    for key, seq in body.items():
        need(seq, 'empty block')
        end = seq[-1]
        if branch := BR.fullmatch(end):
            dest = (branch[2], branch[3])
            need(dest[0] != dest[1], 'ambiguous edge')
        elif jump := JUMP.fullmatch(end):
            dest = (jump[1],)
        else:
            need(RET.fullmatch(end), 'unknown terminator')
            dest = ()
        children[key] = dest
        for label in dest:
            need(label in parents and label != 'entry', 'invalid branch target')
            parents[label].add(key)
    degree = {k: len(v) for k, v in parents.items()}
    todo = deque(k for k in body if not degree[k])
    need(list(todo) == ['entry'], 'unreachable block')
    order = []
    while todo:
        key = todo.popleft()
        order.append(key)
        for label in children[key]:
            degree[label] -= 1
            if not degree[label]:
                todo.append(label)
    need(len(order) == len(body), 'cycle in matrix implementation')
    return [(label, body[label]) for label in order], bounds


class Interpreter:
    header = staticmethod(parse_header)
    loads = STRIDED_LOADS

    def __init__(self, spec, target):
        self.target = target
        self.law = spec.law
        self.q = Obligations(spec)
        self.ranges = Ranges(self.q)
        self.registers = {f'%p{i}': Address(name, 0) for i, name in enumerate(self.law.views)}
        self.dominators = {}
        self.origins = {}
        self.incoming = defaultdict(dict)
        self.splits = {}
        self.vector_ops = 0
        self.dependencies = {}
        self.math = set()
        self.stored = []
        self.strided = []

    def lookup(self, name, block=None):
        need(name in self.registers, f'unknown SSA value {name}')
        origin = self.origins.get(name)
        if origin is not None:
            need(self.dominators[block or self.block] & origin, f'non-dominating SSA definition {name}')
        return self.registers[name]

    def value(self, s, ty, block=None):
        n, w = shape(ty)
        if s.startswith('%'):
            data = self.lookup(s, block)
            need(isinstance(data, Data) and data.width == w and len(data.words) == n, 'wrong operand type')
            return data
        if s == 'poison':
            return Data(w, (None,) * n)
        if s == 'zeroinitializer':
            return Data(w, ('false' if w == 1 else bv(0, w),) * n)
        if s.startswith('<'):
            values = s[1:-1].split(', ')
            need(
                len(values) == n and all(re.fullmatch(rf'i{w} (?:-?\d+|poison)', v) for v in values),
                'bad vector literal',
            )
            return Data(w, tuple(None if v.endswith('poison') else bv(v.split()[1], w) for v in values))
        need(n == 1, 'missing vector lanes')
        if w == 1:
            need(s in ('true', 'false'), 'invalid truth value')
            return Data(1, (s,))
        need(re.fullmatch(r'-?\d+', s), 'invalid constant')
        return Data(w, (bv(s, w),))

    def scalar(self, s, ty, block=None):
        words = self.value(s, ty, block).live()
        need(len(words) == 1, 'scalar required')
        return words[0]

    def address(self, pointer):
        addr = self.lookup(pointer)
        need(isinstance(addr, Address), 'expected row pointer')
        return addr

    def access(self, ty, ptr, align, store=None):
        return self.access_at(self.address(ptr), ty, align, store)

    def access_at(self, address, ty, align, store=None):
        view = self.law.views[address.name]
        n, w = shape(ty)
        size = w // 8
        need(
            view.width == w and int(align) == size and address.offset % size == 0, 'bad width or alignment'
        )
        first = address.offset // size
        need(0 <= first and first + n <= view.size, 'memory access outside declared shape')
        need((store is not None) == (view.mode == 'edit'), 'wrong memory permission')
        keys = [(view.name, j) for j in range(first, first + n)]
        if store is None:
            return Data(w, tuple(self.q.inputs[k] for k in keys))
        for key, value in zip(keys, self.value(store, ty).live(), strict=True):
            self.q.writes[key].append((self.on, value))

    def phi(self, ty, args):
        items = re.findall(rf'\[ ({ATOM}), %([\w.]+) \]', args)
        need(', '.join(f'[ {v}, %{p} ]' for v, p in items) == args, 'unsupported phi')
        edges = self.incoming[self.block]
        need(
            items and len(items) == len(edges) and {p for _, p in items} == set(edges),
            'wrong phi predecessors',
        )
        w = int(ty[1:])
        if self.choice is not None:
            cond, yes, no = self.choice
            arms = {edges[p]: self.scalar(v, ty, p) for v, p in items}
            result = self.q.define(w, f'(ite {cond} {arms[yes]} {arms[no]})')
            return Data(w, (result,))
        result = 'false' if w == 1 else bv(0, w)
        for v, pred in items:
            val = self.scalar(v, ty, pred)
            result = self.q.define(w, f'(ite {edges[pred]} {val} {result})')
        return Data(w, (result,))

    def arithmetic(self, op, flags, w, a, b):
        if w == 1:
            need(op in ('and', 'or', 'xor') and not flags, 'unexpected boolean operation')
            return self.q.define(1, f'({op} {a} {b})')
        result = self.q.define(w, f'(bv{op} {a} {b})')
        if op in ('add', 'sub', 'mul'):
            need(set(flags) <= {'nuw', 'nsw'}, 'invalid arithmetic flags')
            self.ranges.transfer(self.on, op, flags, w, a, b, result)
            return result
        if op in ('shl', 'lshr'):
            self.q.safety.append(implies(self.on, f'(bvult {b} {bv(w, w)})'))
        for flag in flags:
            if flag == 'disjoint':
                need(op == 'or', 'wrong disjoint opcode')
                safe = equal(f'(bvand {a} {b})', bv(0, w))
            else:
                need(
                    op == 'shl' and flag in ('nuw', 'nsw'),
                    'invalid no-wrap operation',
                )
                extend = 'zero_extend' if flag == 'nuw' else 'sign_extend'

                def wide(value):
                    return f'((_ {extend} {w}) {value})'

                safe = equal(wide(result), f'(bv{op} {wide(a)} {wide(b)})')
            self.q.safety.append(implies(self.on, safe))
        if op in ('shl', 'lshr'):
            # The shift count and LLVM poison flags are still checked on
            # this exact path. Propagate only the modular result interval.
            self.ranges.transfer(self.on, op, (), w, a, b, result)
        return result

    def instruction(self, rhs):
        if m := re.fullmatch(
            rf'getelementptr (?:inbounds )?i(8|32|64), ptr ({REG}), i(?:32|64) (\d+)', rhs
        ):
            addr = self.address(m[2])
            offset = addr.offset + int(m[3]) * int(m[1]) // 8
            view = self.law.views[addr.name]
            need(offset < view.width // 8 * view.size, 'address outside row')
            return Address(addr.name, offset)
        if m := re.fullmatch(rf'load ({TYPE}), ptr ({REG}), align (\d+)', rhs):
            return self.access(m[1], m[2], m[3])
        for lanes, width, pattern in self.strided:
            if m := pattern.fullmatch(rhs):
                # The signed stride is in bytes. Use unbounded arithmetic for
                # offsets and reject overflow before projecting each lane.
                base = self.address(m[1])
                stride = int(m[2])
                last = base.offset + (lanes - 1) * stride
                need(last < 1 << 63 and stride % (width // 8) == 0, 'bad vector stride')
                words = []
                for lane in range(lanes):
                    address = Address(base.name, base.offset + lane * stride)
                    value = self.access_at(address, f'i{width}', width // 8)
                    words.append(value.live()[0])
                return Data(width, tuple(words))
        if m := re.fullmatch(r'phi (i(?:1|32|64)) (.*)', rhs):
            return self.phi(m[1], m[2])
        if m := re.fullmatch(rf'freeze ({TYPE}) ({REG})', rhs):
            data = self.value(m[2], m[1])
            # Only identity freezes. A poison lane could choose any bit pattern.
            data.live()
            return data
        if m := re.fullmatch(rf'bitcast <(\d+) x i1> ({REG}) to i(\d+)', rhs):
            width = int(m[1])
            need(width == int(m[3]) and width in (2, 4, 8, 16, 32, 64), 'bad mask width')
            bits = self.value(m[2], f'<{width} x i1>').live()
            # All four AID targets are little endian. Lane zero is the LSB.
            bit = lambda t: f'(ite {t} #b1 #b0)'
            packed = bit(bits[-1])
            for value in reversed(bits[:-1]):
                packed = f'(concat {packed} {bit(value)})'
            return Data(width, (self.q.define(width, packed),))
        if m := re.fullmatch(
            rf'icmp (eq|ne|[us](?:le|lt|ge|gt)) ({TYPE}|i(?:2|4|8|16)) ({VALUE}), ({VALUE})', rhs
        ):
            pred = {'eq': '=', 'ne': 'distinct'}.get(m[1], 'bv' + m[1])
            a, b = self.value(m[3], m[2]), self.value(m[4], m[2])
            need(a.width != 1 or m[1] in ('eq', 'ne'), 'unsupported predicate comparison')
            values = tuple(
                None if x is None or y is None else self.q.define(1, f'({pred} {x} {y})')
                for x, y in zip(a.words, b.words, strict=True)
            )
            return Data(1, values)
        if m := re.fullmatch(rf'select i1 ({ATOM}), ({WORD}|i1) ({ATOM}), \2 ({ATOM})', rhs):
            cond = self.scalar(m[1], 'i1')
            a, b = self.scalar(m[3], m[2]), self.scalar(m[4], m[2])
            w = int(m[2][1:])
            return Data(w, (self.q.define(w, f'(ite {cond} {a} {b})'),))
        if m := re.fullmatch(
            rf'(add|sub|mul|and|or|xor|shl|lshr) ((?:(?:nuw|nsw|disjoint) )*)({TYPE}) ({VALUE}), ({VALUE})',
            rhs,
        ):
            n, w = shape(m[3])
            a, b = self.value(m[4], m[3]).words, self.value(m[5], m[3]).words
            if n > 1 and w in (32, 64) and m[1] in ('add', 'sub', 'mul', 'shl'):
                self.math.add(self.dest)
            # A shuffle may leave a spare lane in the final partial group.
            # These integer operations are lane-local. Poison propagates
            # through that lane, and is still rejected at any observable use.
            lanes = tuple(
                None if x is None or y is None else self.arithmetic(m[1], m[2].split(), w, x, y)
                for x, y in zip(a, b, strict=True)
            )
            return Data(w, lanes)
        if m := re.fullmatch(
            rf'(?:tail )?call (i32|i64) @llvm\.vector\.reduce\.(umin|umax|add)\.v(\d+)\1\(<\3 x \1> ({VALUE})\)',
            rhs,
        ):
            width = int(m[1][1:])
            first, *rest = self.value(m[4], f'<{m[3]} x {m[1]}>').live()
            self.math.add(self.dest)
            for item in rest:
                if m[2] == 'add':
                    first = self.q.define(width, f'(bvadd {first} {item})')
                else:
                    pred = 'bvult' if m[2] == 'umin' else 'bvugt'
                    first = self.q.define(width, f'(ite ({pred} {item} {first}) {item} {first})')
            return Data(width, (first,))
        if m := re.fullmatch(
            rf'(?:tail )?call ({TYPE}) @llvm\.(umin|umax)\.((?:v\d+)?{WORD})\(\1 ({VALUE}), \1 ({VALUE})\)',
            rhs,
        ):
            n, w = shape(m[1])
            need(m[3] == (f'i{w}' if n == 1 else f'v{n}i{w}'), 'invalid intrinsic type')
            a, b = self.value(m[4], m[1]).live(), self.value(m[5], m[1]).live()
            pred = 'bvult' if m[2] == 'umin' else 'bvugt'
            if n > 1:
                self.math.add(self.dest)
            return Data(
                w,
                tuple(self.q.extremum(w, pred, x, y) for x, y in zip(a, b, strict=True)),
            )
        if m := re.fullmatch(
            rf'insertelement ({TYPE}) ({VALUE}), ({WORD}) ({ATOM}), i(?:32|64) (\d+)', rhs
        ):
            vec = self.value(m[2], m[1])
            lanes = list(vec.words)
            pos = int(m[5])
            need(len(lanes) > 1 and pos < len(lanes) and m[3] == f'i{vec.width}', 'bad insert lane')
            lanes[pos] = self.scalar(m[4], m[3])
            return Data(vec.width, tuple(lanes))
        if m := re.fullmatch(rf'extractelement ({TYPE}) ({REG}), i(?:32|64) (\d+)', rhs):
            vec = self.value(m[2], m[1])
            pos = int(m[3])
            need(len(vec.words) > 1 and pos < len(vec.words), 'bad extract lane')
            return Data(vec.width, (vec.words[pos],))
        if m := re.fullmatch(
            rf'shufflevector ({TYPE}) ({VALUE}), \1 ({VALUE}), <(\d+) x i32> ({VALUE})', rhs
        ):
            a, b = self.value(m[2], m[1]), self.value(m[3], m[1])
            n = int(m[4])
            need(1 < n <= 64 and len(a.words) > 1, 'bad shuffle shape')
            mask = ['i32 0'] * n if m[5] == 'zeroinitializer' else m[5][1:-1].split(', ')
            need(
                len(mask) == n and all(re.fullmatch(r'i32 (?:poison|\d+)', s) for s in mask),
                'invalid shuffle',
            )
            lanes = []
            for item in mask:
                if item == 'i32 poison':
                    lanes.append(None)
                else:
                    pos = int(item[4:])
                    need(pos < 2 * len(a.words), 'bad shuffle index')
                    lanes.append((a.words + b.words)[pos])
            return Data(a.width, tuple(lanes))
        raise Rejected('M11', f'unsupported LLVM instruction: {rhs[:128]}')

    def check(self, ir):
        order, bounds = blocks(ir, self.law, self.target, header=self.header, loads=self.loads)
        if self.target == 'riscv64':
            for line in ir.splitlines():
                if form := self.loads.get(line.strip()):
                    need(form not in self.strided, 'duplicate strided load declaration')
                    self.strided.append(form)
        for pos, (label, lines) in enumerate(order):
            self.block = label
            self.choice = None
            edges = self.incoming[label]
            prior = 0
            if label == 'entry':
                self.on = 'true'
            else:
                prior = (1 << pos) - 1
                for pred in edges:
                    prior &= self.dominators[pred]
                need(edges, 'missing incoming edge')
                if len(edges) == 1:
                    self.on = next(iter(edges.values()))
                else:
                    joined = self.q.define(1, f'(or {" ".join(edges.values())})')
                    split = self.splits.get(frozenset(edges.values())) if len(edges) == 2 else None
                    if split:
                        self.q.reconverged = True
                        # The exact two complementary SSA edge identities
                        # survived the arms. Verify coverage before sharing
                        # the parent predicate and using its condition in phi.
                        self.on, self.choice = split
                        self.q.safety.append(equal(joined, self.on))
                    else:
                        self.on = joined
            self.dominators[label] = prior | (1 << pos)
            for line in lines[:-1]:
                if m := re.fullmatch(rf'store ({TYPE}) ({VALUE}), ptr ({REG}), align (\d+)', line):
                    self.access(m[1], m[3], m[4], m[2])
                    self.stored.extend(re.findall(REG, m[2]))
                else:
                    m = re.fullmatch(rf'({REG}) = (.+)', line)
                    need(m and m[1] not in self.registers, f'unsupported statement {line[:128]}')
                    self.dest = m[1]
                    self.registers[m[1]] = self.instruction(m[2])
                    self.dependencies[m[1]] = re.findall(REG, m[2])
                    self.origins[m[1]] = 1 << pos
            end = lines[-1]
            if m := BR.fullmatch(end):
                cond = self.scalar(m[1], 'i1')
                for to, guard in [(m[2], cond), (m[3], f'(not {cond})')]:
                    self.incoming[to][label] = self.q.define(1, joint(self.on, guard))
                yes, no = (self.incoming[k][label] for k in (m[2], m[3]))
                self.splits[frozenset((yes, no))] = (self.on, (cond, yes, no))
            elif m := JUMP.fullmatch(end):
                self.incoming[m[1]][label] = self.on
            else:
                m = RET.fullmatch(end)
                w = self.law.status
                need(m and int(m[1]) == w, 'invalid return')
                result = self.scalar(m[2], f'i{w}')
                if bounds:
                    lo, hi = (n % (1 << w) for n in bounds)
                    need(lo != hi, 'unsupported range attribute')
                    op = 'and' if lo < hi else 'or'
                    valid = f'({op} (bvuge {result} {bv(lo, w)}) (bvult {result} {bv(hi, w)}))'
                    self.q.safety.append(implies(self.on, valid))
                self.q.returns.append((self.on, result))
        # A packed predicate in a guard, a dead instruction or a vector copy
        # alone does not count as SIMD arithmetic on the stored data.
        used = set()
        while self.stored:
            name = self.stored.pop()
            if name not in used:
                used.add(name)
                self.stored.extend(self.dependencies.get(name, ()))
        self.vector_ops = len(used & self.math)
        return self.q.prove()
