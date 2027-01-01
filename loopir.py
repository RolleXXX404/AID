"""Lower finite proof copies to counted LLVM loops, without modifying proof graphs.

Producer references belong to the checked graph or an identical fresh replay.
Loop boundaries only select intervals of this graph. No instructions are inferred
from spelling, numeric coincidences, instruction repetition or line numbers.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, replace
import re
from types import MappingProxyType
from typing import NamedTuple

from aidopt import fuse_guards
from flow import Branch, Checked, Compute, Graph, Jump, Ref, Repeat, Step
from floatlower import llvm_type
from flowcheck import require
from lower import Emitter
from syntax import LoopSite, Node, Procedure, ShiftedIndex

POLICIES = ('expand', 'auto', 'keep', '2', '4', '8', '16')
BACKEDGE = ', !llvm.loop !AID'
VECTOR_EDGE = BACKEDGE + '.vector'


@dataclass(frozen=True, slots=True)
class Selection:
    """Overrides select the source for/do by location or explicit name."""

    default: str
    sites: tuple[tuple[int, int, str], ...]
    labels: tuple[tuple[str, str], ...] = ()

    def __post_init__(self):
        if type(self.default) is not str or self.default not in POLICIES or type(self.sites) is not tuple:
            raise ValueError('invalid loop selection')
        seen = set()
        for item in self.sites:
            if type(item) is not tuple or len(item) != 3:
                raise ValueError('expected (line, column, policy)')
            line, col, choice = item
            if (
                any(type(i) is not int or not 1 <= i < 1 << 64 for i in (line, col))
                or type(choice) is not str
                or choice not in POLICIES
            ):
                raise ValueError('invalid loop override')
            if (line, col) in seen:
                raise ValueError(f'duplicate loop override at {line}:{col}')
            seen.add((line, col))
        if type(self.labels) is not tuple:
            raise ValueError('invalid loop label selection')
        used = set()
        for item in self.labels:
            if type(item) is not tuple or len(item) != 2:
                raise ValueError('expected (label, policy)')
            label, choice = item
            if (
                type(label) is not str
                or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', label)
                or type(choice) is not str
                or choice not in POLICIES
            ):
                raise ValueError('invalid named loop override')
            if label in used:
                raise ValueError(f'duplicate loop override at {label}')
            used.add(label)

    @classmethod
    def parse(cls, default, values):
        sites = []
        labels = []
        for value in values:
            if named := re.fullmatch(r'([A-Za-z_][A-Za-z_0-9]*)=(.+)', value):
                labels.append((named[1], named[2]))
                continue
            match = re.fullmatch(r'([1-9][0-9]{0,19}):([1-9][0-9]{0,19})=(.+)', value)
            if not match:
                raise ValueError('expected --loop-at LINE:COLUMN=POLICY or LABEL=POLICY')
            sites.append((int(match[1]), int(match[2]), match[3]))
        return cls(default, tuple(sorted(sites)), tuple(sorted(labels)))

    def validate(self, procedures):
        if self.labels:
            procedures = tuple(procedures)
            sites = list(self.sites)
            for name, choice in self.labels:
                matches = [p.loop_labels[name] for p in procedures if name in p.loop_labels]
                if len(matches) != 1:
                    procedures[0].name.fail('E80', f'expected one loop named {name}, found {len(matches)}')
                t = matches[0]
                if any((line, col) == (t.line, t.col) for line, col, _ in sites):
                    t.fail('E80', f'duplicate loop override at {name}')
                sites.append((t.line, t.col, choice))
            return Selection(self.default, tuple(sorted(sites))).validate(procedures)
        missing = {(line, col) for line, col, _ in self.sites}
        stack = [proc.body for proc in procedures]
        while stack and missing:
            item = stack.pop()
            if isinstance(item, Node):
                if isinstance(item.loop, LoopSite):
                    missing.discard((item.t.line, item.t.col))
                stack.append(item.args)
            elif isinstance(item, tuple):
                stack.extend(item)
        if missing:
            line, col = min(missing)
            raise ValueError(f'no loop at {line}:{col}')
        return self

    def arguments(self):
        return [
            f'--loops={self.default}',
            *(f'--loop-at={line}:{col}={p}' for line, col, p in self.sites),
            *(f'--loop-at={label}={p}' for label, p in self.labels),
        ]


def policy(mode):
    if type(mode) is Selection:
        return mode
    if type(mode) is not str or mode not in POLICIES:
        raise ValueError(f'expected loop policy {", ".join(POLICIES)}')
    return mode


def short_mask(proc, index, step, count):
    """Cost hint for short Wasm reductions. No change to operations or bounds."""
    if count not in (8, 12, 16):
        return False
    body = step.args[1]
    if not 1 <= len(body) <= 2:
        return False
    params = {name.s: ty for name, ty in proc.params}
    updates, offsets = set(), set()
    view = None
    for inst in body:
        if inst.op != 'assign':
            return False
        dest, expr = inst.args
        if dest.s in updates or expr.op not in ('|', '&', '^'):
            return False
        updates.add(dest.s)
        old, item = expr.args
        if old.op != 'name' or old.t.s != dest.s:
            return False
        # A second indexed operand is a different cost case for SLP.
        if item.op == '^':
            item, scalar = item.args
            ty = params.get(scalar.t.s)
            if scalar.op != 'name' or ty is None or ty.kind != 'int':
                return False
        ty = params.get(item.t.s)
        if item.op != 'index' or ty is None or ty.kind != 'view' or ty.width != 32:
            return False
        if view is not None and view != item.t.s:
            return False
        view = item.t.s
        sub, = item.args
        offset = 0
        if sub.op == '+':
            sub, amount = sub.args
            if amount.op != 'lit' or amount.loop is not None:
                return False
            offset = amount.args[0]
        if sub.op != 'lit' or sub.loop != index:
            return False
        offsets.add(offset)
    # One eight-word pass alone did not amortize horizontal reduction.
    return offsets == ({0, 8} if count == 8 else {0})


def decision(site, kind, mode, simd, target, live, *, mask=False):
    size = site.stop - site.start
    if size < 2:
        return 0, 'zero-or-one'
    if site.barrier:
        return 0, site.barrier
    if not live:
        return 0, 'terminal-body'
    if mode == 'expand':
        return 0, 'explicit'
    if mode == 'auto':
        if mask and kind == 'fixed' and simd and target == 'wasm32':
            return 1, 'vector-reduction'
        if size <= (16 if kind == 'fixed' else 4):
            return 0, 'short'
        # A long group followed by independent loop vectorization can
        # consume the entire trip count on wider or scalable targets.
        if simd and (kind == 'dynamic' or (kind == 'fixed' and target != 'aarch64')):
            return 1, 'vectorizer'
        # Bound local duplication. A grouped dynamic loop needs a single
        # cleanup body, whereas fixed ranges and polls peel the exact tail.
        for factor in (8, 4, 2) if kind == 'dynamic' else (16, 8, 4, 2):
            tail = 1 if kind == 'dynamic' else size % factor
            if 3 * (factor + tail) <= size:
                return factor, 'bounded-group'
        return 1, 'single'
    if mode == 'keep':
        return 1, 'keep'
    factor = int(mode)
    return (factor, 'partial') if size >= 2 * factor else (0, 'short')


def metadata(ir, simd):
    """Use one distinct loop ID per backedge, in final declaration order."""
    if BACKEDGE not in ir:
        return ir
    lines = ir.splitlines()
    tags = ['!0 = !{!"llvm.loop.unroll.disable"}']
    if VECTOR_EDGE in ir:
        require(simd, 'expected SIMD for a vector follow-up')
        # Disable scalar unrolling. Only the result of a successful
        # vectorization gets the request to unroll the remaining groups.
        tags.extend([
            '!1 = !{!"llvm.loop.unroll.full"}',
            '!2 = !{!"llvm.loop.isvectorized", i32 1}',
            '!3 = !{!"llvm.loop.vectorize.followup_vectorized", !1, !2}',
        ])
    elif not simd:
        # A stock x86 target can otherwise version the loop on a runtime
        # pointer-distance check, even when the SIMD profile was not selected.
        tags.append('!1 = !{!"llvm.loop.vectorize.enable", i1 false}')
    options = '!0' if simd else '!0, !1'
    for i, line in enumerate(lines):
        edge = VECTOR_EDGE if line.endswith(VECTOR_EDGE) else BACKEDGE
        if line.endswith(edge):
            n = len(tags)
            lines[i] = line.removesuffix(edge) + f', !llvm.loop !{n}'
            props = '!0, !3' if edge == VECTOR_EDGE else options
            tags.append(f'!{n} = distinct !{{!{n}, {props}}}')
    return '\n'.join([*lines, '', *tags, ''])


@dataclass(frozen=True, slots=True)
class Point:
    names: Mapping[str, Ref] | None
    limit: Ref | None = None
    position: int = -1


@dataclass(frozen=True, slots=True)
class Layout:
    """Positions and operand provenance only. No proof results or LLVM IR."""

    procedure: Procedure
    graph: Graph
    before: Mapping[int, Point]
    after: Mapping[int, Point]
    attempts: Mapping[tuple[int, int], Point]
    # A short-circuit test already entered its stop block at this point.
    # Its second component is the label for the retry edge.
    tests: Mapping[tuple[int, int], tuple[Point, Ref | str]]
    failures: Mapping[int, tuple[Point, str]]
    literals: Mapping[int, tuple[Ref, str | ShiftedIndex]]
    stores: Mapping[int, str | ShiftedIndex]
    entries: Mapping[str, int]
    regions: Mapping[int, Node]
    tape: tuple


class Trace:
    """Place typed boundaries on the replay, including empty and nested scopes."""

    def __init__(self):
        self.events = {}
        self.watch = {}
        self.before = {}
        self.after = {}
        self.attempts = {}
        self.tests = {}
        self.failures = {}
        self.literals = {}
        self.stores = {}
        self.sites = []

    def mark(self, c, env, limit=None):
        label = c.current
        offset = len(c.instructions)
        if c.blocks and c.blocks[-1].label == label:
            offset = len(c.blocks[-1].instructions) + 1  # already terminated
        names = (
            None if env is None else MappingProxyType({k: env.names[k].ref for k in sorted(env.mutable)})
        )
        point = Point(names, env.names[limit].ref if limit else None)
        self.events.setdefault((label, offset), []).append(point)
        return point

    def start(self, c, st, env):
        if isinstance(st.loop, LoopSite):
            self.sites.append(st)
            self.watch[id(st)] = None
            if st.op == 'scope':
                _, body, _ = st.args
                site = st.loop
                steps = body[2:] if site.dynamic else body
                count = site.stop - site.start
                require(
                    0 <= count <= 256 and len(steps) == max(count, 1), 'range and proof copies disagree'
                )
                if count:
                    # Dynamic loops need one additional body for cleanup.
                    # Static ranges read at most 16 steps plus a tail <16.
                    for j, part in enumerate(steps):
                        if j >= 17 and (site.dynamic or j < count - 15):
                            continue
                        if site.dynamic:
                            self.watch[id(part)] = body[0].args[0].s
                            part = part.args[1][0]
                        self.watch[id(part)] = None
            else:
                require(
                    st.op == 'retry' and 1 <= st.loop.stop == len(st.args[0]) <= 256,
                    'attempts and proof copies disagree',
                )
        if id(st) in self.watch:
            self.before[id(st)] = self.mark(c, env, self.watch[id(st)])

    def end(self, c, st, env):
        if id(st) in self.watch:
            self.after[id(st)] = self.mark(c, env)

    def attempt(self, c, st, i, env):
        if i < 16 or i >= st.loop.stop - 15:
            self.attempts[id(st), i] = self.mark(c, env)

    def test(self, c, st, i, env, ref):
        if (id(st), i) in self.attempts:
            self.tests[id(st), i] = (self.mark(c, env), ref)

    def failure(self, c, st, env, join):
        self.failures[id(st)] = (self.mark(c, env), join)

    def literal(self, node, ref):
        self.literals[id(ref)] = (ref, node.loop)

    def store(self, st, inst):
        self.stores[id(inst)] = st.loop

    def freeze(self, proc, graph):
        # Entry labels and terminators remain distinct from operand definitions.
        tape, entries, positions = [], {}, {}
        for block in graph.blocks:
            entries[block.label] = len(tape)
            tape.append(('enter', block))
            for i, op in enumerate((*block.instructions, block.end, None)):
                for marker in self.events.pop((block.label, i), ()):
                    point = replace(marker, position=len(tape))
                    positions[id(marker)] = point
                    tape.append(('mark', point))
                if i < len(block.instructions):
                    tape.append(('op', op))
                elif op is not None:
                    tape.append(('end', block))
        require(not self.events, 'unmapped loop boundaries')
        before = {key: positions[id(m)] for key, m in self.before.items()}
        after = {key: positions[id(m)] for key, m in self.after.items()}

        def lock(table):
            return MappingProxyType({key: (positions[id(m)], value) for key, (m, value) in table.items()})

        regions = {before[id(st)].position: st for st in self.sites}
        return Layout(
            proc,
            graph,
            MappingProxyType(before),
            MappingProxyType(after),
            MappingProxyType({key: positions[id(m)] for key, m in self.attempts.items()}),
            lock(self.tests),
            lock(self.failures),
            MappingProxyType(self.literals.copy()),
            MappingProxyType(self.stores.copy()),
            MappingProxyType(entries),
            MappingProxyType(regions),
            tuple(tape),
        )


@dataclass
class Counter:
    header: str
    lane: int
    start: int
    used32: bool = False
    used64: bool = False

    def operand(self, width):
        self.used32 |= width == 32
        self.used64 |= width == 64
        return self.name + ('.word' if width == 32 else '')

    @property
    def name(self):
        return f'%l{self.header}.i' + (f'.{self.lane}' if self.lane else '')

    def definitions(self):
        if self.lane and (self.used32 or self.used64):
            yield f'  {self.name} = add i64 %l{self.header}.i, {self.lane}'
        if self.used32:
            yield f'  {self.name}.word = trunc i64 {self.name} to i32'


class Frame(NamedTuple):
    first: int
    predecessor: str
    refs: Mapping[str, Ref]
    initial: dict[str, str]
    pending: dict[tuple[str, int], Ref]
    start: int | str


class LoopEmitter(Emitter):
    def __init__(self, *args, trace, mode, report, **options):
        super().__init__(*args, **options)
        self.trace = trace
        self.mode = mode.default if isinstance(mode, Selection) else mode
        self.overrides = (
            {(line, col): p for line, col, p in mode.sites} if isinstance(mode, Selection) else {}
        )
        self.report = report
        self.labels = 0
        self.current = 'entry'
        self.indices = {}
        self.blocks = {'entry': 'entry'}
        self.departures = {}
        self.staged = {'entry': {}}
        self.extracts = {}

    def index_operand(self, key, constant, width):
        name, delta = (key.name, key.delta) if isinstance(key, ShiftedIndex) else (key, 0)
        if name not in self.indices:
            return str(constant)
        counter = self.indices[name]
        require(counter.start + counter.lane + delta == constant, 'wrong induction operand')
        if not delta:
            return counter.operand(width)
        # A large source index can become a small offset. Apply the full
        # checked displacement before converting to the GEP index width.
        op = 'add' if delta > 0 else 'sub'
        shifted = self.fresh(f'{op} i64 {counter.operand(64)}, {abs(delta)}')
        return self.fresh(f'trunc i64 {shifted} to i32') if width == 32 else shifted

    def ref(self, value):
        if type(value.key) is int and (source := self.trace.literals.get(id(value))):
            ref, name = source
            require(ref is value, 'lost literal identity')
            return self.index_operand(name, value.key, value.width)
        return super().ref(value)

    def store_index(self, inst):
        return self.index_operand(self.trace.stores.get(id(inst)), super().store_index(inst), 32)

    def new_label(self):
        self.labels += 1
        return f'b{self.labels}'

    def label(self, key):
        if key not in self.blocks:
            self.blocks[key] = self.new_label()
        return self.blocks[key]

    def mark(self, label):
        self.current = label
        self.lines.append(label + ':')

    def jump(self, label):
        self.ins(f'br label %{label}')

    def phi(self, inst):
        # A compact loop can change the real predecessor of an enclosing join.
        incoming = tuple((self.departures[k], v) for k, v in inst.incoming)
        return super().phi(replace(inst, incoming=incoming))

    def enter(self, block):
        self.mark(self.label(block.label))
        if self.proc.workspaces and block.label == 'entry':
            self.project_workspace()
        self.pending = self.staged.pop(block.label)
        if block.label in self.extracts:
            key, value = self.extracts.pop(block.label)
            self.values[key] = self.fresh(value)

    def open_walk(self, inst, pre):
        super().open_walk(inst, self.departures[pre])

    def end(self, block):
        key = block.label
        self.departures[key] = self.current
        end = block.end
        if isinstance(end, Step):
            self.close_walk(end,self.label(end.header),None)
        elif isinstance(end, Repeat):
            self.staged[end.target] = self.pending
            self.close_walk(end, self.label(end.header), self.label(end.target))
        elif isinstance(end, Jump):
            self.staged.setdefault(end.target, self.pending)
            self.jump(self.label(end.target))
        elif isinstance(end, Branch):
            self.branch(self.ref(end.condition), self.label(end.yes), self.label(end.no))
            self.staged[end.yes], self.staged[end.no] = self.pending, self.pending.copy()
        elif isinstance(end, Checked):
            mapped = replace(end, failure=self.label(end.failure), success=self.label(end.success))
            self.extracts[end.success] = self.checked(mapped)
            self.staged[end.failure], self.staged[end.success] = self.pending.copy(), self.pending
        else:
            self.finish(end, self.pending)

    def emit(self, start, stop):
        tape = self.trace.tape
        i = start
        while i < stop:
            kind, item = tape[i]
            if kind == 'enter':
                self.enter(item)
            elif kind == 'end':
                self.end(item)
            elif kind == 'op':
                self.instruction(item, self.pending)
            elif i in self.trace.regions:
                st = self.trace.regions[i]
                finish = self.trace.after[id(st)]
                require(i < finish.position < stop, 'overlapping loop intervals')
                if self.region(st, item, finish):
                    i = finish.position
            i += 1

    def region(self, st, entry, finish):
        trace = self.trace
        site = st.loop
        kind = 'retry' if st.op == 'retry' else 'dynamic' if site.dynamic else 'fixed'
        live = finish.names is not None
        if kind != 'retry':
            index, statements, _ = st.args
            steps = statements[2:] if site.dynamic else statements
            scopes = [s.args[1][0] for s in steps] if site.dynamic and site.stop > site.start else steps
            if site.stop > site.start:
                live &= trace.after[id(scopes[0])].names is not None
        effective = self.overrides.get((st.t.line, st.t.col), self.mode)
        count = site.stop - site.start
        mask = (
            effective == 'auto' and kind == 'fixed' and self.target == 'wasm32'
            and self.simd and not self.protected and count >= 8
            and short_mask(self.proc, index.s, scopes[0], count)
        )
        factor, reason = decision(
            site, kind, effective, self.simd and not self.protected, self.target, live, mask=mask
        )
        if self.report is not None:
            self.report.append(
                dict(
                    symbol=self.proc.symbol,
                    line=st.t.line,
                    column=st.t.col,
                    kind=kind,
                    policy=effective,
                    start=site.start,
                    maximum=count,
                    strategy='expanded' if not factor else 'kept' if factor == 1 else 'partial',
                    reason=reason,
                    factor=factor or None,
                    tail=None if site.dynamic and factor > 1 else count % factor if factor else 0,
                    cleanup=site.dynamic and factor > 1,
                )
            )
        if not factor:
            if kind == 'retry':
                # The ordinary frontend reserves this exit before the first test.
                self.label(trace.failures[id(st)][1])
            return False
        if kind == 'retry':
            self.retry(st, entry, finish, factor)
        else:
            head = trace.before[id(steps[0])]
            self.emit(entry.position + 1, head.position)
            self.counted(index.s, site, head, scopes, factor, finish, mask)
        return True

    def open(self, head, header, start):
        # A pending publication stores the value at stage time, even if an
        # early exit inside the loop publishes it after changing a local.
        saved = self.pending.copy()
        for i, (slot, ref) in enumerate(saved.items()):
            key = f'held.{header}.{i}'
            self.values[key] = self.ref(ref)
            self.pending[slot] = replace(ref, key=key)
        pre = self.current
        initial = {k: self.ref(v) for k, v in head.names.items()}
        self.jump(header)
        self.mark(header)
        first = len(self.lines)
        self.lines += [''] * (1 + len(initial))
        for i, ref in enumerate(head.names.values()):
            self.values[ref.key] = f'%l{header}.m{i}'
        return Frame(first, pre, head.names, initial, saved, start)

    def close(self, frame, after, header, latch, *, dynamic=False):
        first, pre, refs, initial, saved, start = frame
        self.lines[first] = f'  %l{header}.i = phi i64 [ {start}, %{pre} ], [ %l{header}.next, %{latch} ]'
        back = {name: self.ref(after.names[name]) for name in refs}
        outgoing = {}
        for i, (name, ref) in enumerate(refs.items()):
            old = initial[name]
            phi = f'%l{header}.m{i}'
            value = back[name]
            self.lines[first + i + 1] = (
                f'  {phi} = phi {llvm_type(ref)} [ {old}, %{pre} ], [ {value}, %{latch} ]'
            )
            self.values[ref.key] = old
            outgoing[name] = old if value == phi else phi if dynamic else value
        self.pending = saved
        return outgoing

    def bind(self, point, values):
        for name, value in values.items():
            ref = point.names[name]
            require(type(ref.key) is str, 'expected SSA binding on loop exit')
            self.values[ref.key] = value

    def counted(self, name, site, head, scopes, factor, finish, mask):
        start = site.start
        count = site.stop - start
        if not site.dynamic:
            main = count - count % factor
            edge = VECTOR_EDGE if mask else BACKEDGE
            outgoing = self.chunk(name, head, scopes[:factor], start, start, start + main, False, edge)
            if main < count:
                tail = self.trace.before[id(scopes[main])]
                self.bind(tail, outgoing)
                self.emit(tail.position + 1, finish.position)
            else:
                self.bind(finish, outgoing)
            return
        stop = self.ref(head.limit)
        if head.limit.width == 32:
            stop = self.fresh(f'zext i32 {stop} to i64')
        copy_base = start
        if factor > 1:
            # Compute the maximal complete prefix without n-start wrapping
            # when the dynamic bound is less than the first index.
            if start:
                short = self.fresh(f'icmp ult i64 {stop}, {start}')
                top = self.fresh(f'select i1 {short}, i64 {start}, i64 {stop}')
                distance = self.fresh(f'sub i64 {top}, {start}')
                leftover = self.fresh(f'and i64 {distance}, {factor - 1}')
                end = self.fresh(f'sub i64 {top}, {leftover}')
            else:
                end = self.fresh(f'and i64 {stop}, -{factor}')
            outgoing = self.chunk(name, head, scopes[:factor], start, copy_base, end, True)
            head = self.trace.before[id(scopes[factor])]
            self.bind(head, outgoing)
            copy_base += factor
            scopes = scopes[factor:]
            start = end
        # A separate checked copy for the final 0..K-1 scalar iterations.
        self.bind(finish, self.chunk(name, head, scopes[:1], start, copy_base, stop, True))

    def chunk(self, name, head, scopes, start, copy_base, stop, dynamic, edge=BACKEDGE):
        header = self.new_label()
        body = self.new_label() if dynamic else None
        latch, exit_ = self.new_label(), self.new_label()
        frame = self.open(head, header, start)
        if dynamic:
            self.ins(f'%l{header}.more = icmp ult i64 %l{header}.i, {stop}')
            self.branch(f'%l{header}.more', body, exit_)
            self.mark(body)
        for lane, scope in enumerate(scopes):
            before = self.trace.before[id(scope)]
            if dynamic and lane:
                # The original DAG merged the skipped alternative here.
                # This lane executes only inside a complete group.
                previous = self.trace.after[id(scopes[lane - 1])]
                self.bind(before, {n: self.ref(previous.names[n]) for n in head.names})
            after = self.trace.after[id(scope)]
            counter = Counter(header, lane, copy_base)
            self.indices[name] = counter
            pos = len(self.lines)
            self.emit(before.position + 1, after.position)
            self.lines[pos:pos] = counter.definitions()
            del self.indices[name]
        outgoing = self.close(frame, after, header, latch, dynamic=dynamic)
        self.jump(latch)
        self.mark(latch)
        self.ins(f'%l{header}.next = add i64 %l{header}.i, {len(scopes)}')
        if dynamic:
            self.ins(f'br label %{header}' + BACKEDGE)
        else:
            self.ins(f'%l{header}.more = icmp ult i64 %l{header}.next, {stop}')
            self.ins(f'br i1 %l{header}.more, label %{header}, label %{exit_}' + edge)
        self.mark(exit_)
        return outgoing

    def retry(self, st, entry, finish, factor):
        failed, join = self.trace.failures[id(st)]
        count = st.loop.stop
        main = count - count % factor
        header, latch, failure, done = [self.new_label() for _ in range(4)]
        incoming = []
        frame = self.open(entry, header, 0)

        def group(start, end, last, values=None):
            for i in range(start, end):
                begin = self.trace.attempts[id(st), i]
                tested, cond = self.trace.tests[id(st), i]
                if values is not None:
                    self.bind(begin, values)
                self.emit(begin.position + 1, tested.position)
                values = {n: self.ref(tested.names[n]) for n in entry.names}
                incoming.append((self.current, values))
                if isinstance(cond, str):
                    self.jump(done)
                    self.mark(self.label(cond))
                    self.pending = self.staged.pop(cond)
                    if i + 1 == end:
                        self.jump(last)
                    continue
                target = last if i + 1 == end else self.new_label()
                self.branch(self.ref(cond), target, done)
                if i + 1 < end:
                    self.mark(target)
            return tested, values

        tested, _ = group(0, factor, latch)
        outgoing = self.close(frame, tested, header, latch)
        self.mark(latch)
        self.ins(f'%l{header}.next = add i64 %l{header}.i, {factor}')
        self.ins(f'%l{header}.more = icmp ult i64 %l{header}.next, {main}')
        tail = self.new_label() if main < count else failure
        self.ins(f'br i1 %l{header}.more, label %{header}, label %{tail}' + BACKEDGE)
        if main < count:
            self.mark(tail)
            _, outgoing = group(main, count, failure, outgoing)
        self.mark(failure)
        pending = self.pending.copy()
        self.bind(failed, outgoing)
        self.emit(failed.position + 1, self.trace.entries[join])
        self.pending = pending
        self.mark(done)
        # The false edge from each when has its own post-body values.
        # An unchanged carrier must still refer to the entry definition.
        result = {}
        for i, (name, ref) in enumerate(entry.names.items()):
            old = frame.initial[name]
            choices = [(label, vals[name]) for label, vals in incoming]
            if all(v in (old, f'%l{header}.m{i}') for _, v in choices):
                result[name] = old
            elif all(v == choices[0][1] for _, v in choices):
                result[name] = choices[0][1]
            else:
                terms = ', '.join(f'[ {v}, %{label} ]' for label, v in choices)
                result[name] = self.fresh(f'phi {llvm_type(ref)} {terms}')
        self.bind(finish, result)

    def function(self, graph):
        self.header(graph)
        if any(isinstance(i, Compute) and i.op == 'bounded_pow2' for i in graph.blocks[0].instructions):
            # Resume the numbering of the retained guard after removing
            # either one interval or the two ordinary bound checks.
            self.labels = int(graph.blocks[0].end.yes[1:]) - 1
        self.emit(0, len(self.trace.tape))
        require(not self.staged and not self.extracts, 'unresolved control flow after loop lowering')
        self.lines.append('}')
        return '\n'.join(self.lines)


def lower_loops(unit, functions, decls, simd, protected, mode, report, layout):
    from check import Checker

    proc = unit.procedure
    if layout is None:
        # A caller may request a compact view of a previously expanded build.
        checker = Checker(proc, {}, unit.target, functions)
        trace = checker.trace = Trace()
        replay = checker.function()
        if replay != unit.graph:
            replay = fuse_guards(proc, replay)
        require(replay == unit.graph, 'loop replay disagrees with verified graph')
        layout = trace.freeze(proc, replay)
    else:
        require(
            type(layout) is Layout and layout.procedure is proc and layout.graph is unit.graph,
            'loop layout does not belong to the verified graph',
        )
    emitter = LoopEmitter(
        proc, decls, unit.target, simd=simd, protected=protected, mode=mode, trace=layout, report=report
    )
    return emitter.function(layout.graph)


def requirements(module, names):
    if type(names) not in (tuple, list) or any(type(n) is not str or not n for n in names):
        raise ValueError('expected a sequence of names for --require-loop')
    result = []
    for name in names:
        key = module.resolve(name)
        if key not in module.exports:
            raise ValueError(f'expected an exported procedure for --require-loop: {name}')
        if key not in result:
            result.append(key)
    return result


def report(module, mode, decisions, counts, required):
    from collections import Counter

    labels = {(t.line, t.col): key for p in module.procs.values() for key, t in p.loop_labels.items()}
    for row in decisions:
        if (row['line'], row['column']) in labels:
            row['label'] = labels[row['line'], row['column']]

    planned = Counter(row['symbol'] for row in decisions if row['factor'])
    planned.update(row['symbol'] for row in decisions if row['cleanup'])
    raw, optimized = counts['raw'], counts['target']
    require(set(raw) == {proc.symbol for proc in module.procs.values()}, 'unexpected loop audit symbols')
    require(all(planned[k] == raw[k] for k in raw), 'loop schedule and LLVM backedges disagree')
    for key in required:
        if not (raw.get(key) and optimized.get(key)):
            name = module.source_name(key)
            raise ValueError(
                f'no retained loop in {name} (raw {raw.get(key, 0)}, target {optimized.get(key, 0)})'
            )
    if type(mode) is Selection:
        resolved = mode.validate(module.procs.values())
        overrides = []
        for line, col, p in resolved.sites:
            item = dict(line=line, column=col, policy=p)
            if (line, col) in labels:
                item['label'] = labels[line, col]
            overrides.append(item)
        return dict(
            policy=mode.default,
            overrides=overrides,
            required=required,
            decisions=decisions,
            backedges=counts,
        )
    return dict(policy=mode, required=required, decisions=decisions, backedges=counts)
