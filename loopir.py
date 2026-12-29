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

from aidopt import fuse_guards
from flow import Branch, Checked, Compute, Graph, Jump, Ref
from flowcheck import require
from lower import Emitter
from syntax import LoopSite, Node, Procedure

POLICIES = ('expand', 'auto', 'keep', '2', '4', '8', '16')
BACKEDGE = ', !llvm.loop !AID'


@dataclass(frozen=True, slots=True)
class Selection:
    """Overrides use the location of the source for/do, before any expansion."""

    default: str
    sites: tuple[tuple[int, int, str], ...]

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

    @classmethod
    def parse(cls, default, values):
        sites = []
        for value in values:
            match = re.fullmatch(r'([1-9][0-9]{0,19}):([1-9][0-9]{0,19})=(.+)', value)
            if not match:
                raise ValueError('expected --loop-at LINE:COLUMN=POLICY')
            sites.append((int(match[1]), int(match[2]), match[3]))
        return cls(default, tuple(sorted(sites)))

    def validate(self, procedures):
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

    def arguments(self):
        return [f'--loops={self.default}', *(f'--loop-at={line}:{col}={p}' for line, col, p in self.sites)]


def policy(mode):
    if type(mode) is Selection:
        return mode
    if type(mode) is not str or mode not in POLICIES:
        raise ValueError(f'expected loop policy {", ".join(POLICIES)}')
    return mode


def decision(site, kind, mode, simd, live):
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
        limit = (16 if simd else 8) if kind == 'fixed' else 4
        return (0, 'short') if size <= limit else (1, 'large')
    if mode == 'keep' or kind != 'fixed':
        return 1, 'keep'
    factor = int(mode)
    return (factor, 'partial') if size >= 2 * factor else (0, 'short')


def metadata(ir):
    """Use one distinct loop ID per backedge, in final declaration order."""
    if BACKEDGE not in ir:
        return ir
    lines = ir.splitlines()
    tags = ['!0 = !{!"llvm.loop.unroll.disable"}']
    for i, line in enumerate(lines):
        if line.endswith(BACKEDGE):
            n = len(tags)
            lines[i] = line.removesuffix(BACKEDGE) + f', !llvm.loop !{n}'
            tags.append(f'!{n} = distinct !{{!{n}, !0}}')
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
    tests: Mapping[int, tuple[Point, Ref]]
    failures: Mapping[int, tuple[Point, str]]
    literals: Mapping[int, tuple[Ref, str]]
    stores: Mapping[int, str]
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
                    # Dynamic loops only need the first checked body. For
                    # fixed ranges the largest group is 16 and its tail <16.
                    for j, part in enumerate(steps):
                        if (j > 0 and site.dynamic) or (16 <= j < count - 15):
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

    def test(self, c, st, env, ref):
        self.tests[id(st)] = (self.mark(c, env), ref)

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

    def ref(self, value):
        if type(value.key) is int and (source := self.trace.literals.get(id(value))):
            ref, name = source
            require(ref is value, 'lost literal identity')
            if name in self.indices:
                counter = self.indices[name]
                require(counter.start + counter.lane == value.key, 'wrong induction operand')
                return counter.operand(value.width)
        return super().ref(value)

    def store_index(self, inst):
        key = self.trace.stores.get(id(inst))
        if key in self.indices:
            counter = self.indices[key]
            require(counter.start + counter.lane == inst.index, 'wrong store induction operand')
            return counter.operand(32)
        return inst.index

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
        self.pending = self.staged.pop(block.label)
        if block.label in self.extracts:
            key, value = self.extracts.pop(block.label)
            self.values[key] = self.fresh(value)

    def end(self, block):
        key = block.label
        self.departures[key] = self.current
        end = block.end
        if isinstance(end, Jump):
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
        factor, reason = decision(site, kind, effective, self.simd, live)
        count = site.stop - site.start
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
                    tail=count % factor if factor else 0,
                )
            )
        if not factor:
            if kind == 'retry':
                # The ordinary frontend reserves this exit before the first test.
                self.label(trace.failures[id(st)][1])
            return False
        if kind == 'retry':
            self.retry(st, entry, finish)
        else:
            head = trace.before[id(steps[0])]
            self.emit(entry.position + 1, head.position)
            self.counted(index.s, site, head, scopes, factor, finish)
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
        return first, pre, head.names, initial, saved, start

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
                f'  {phi} = phi i{ref.width} [ {old}, %{pre} ], [ {value}, %{latch} ]'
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

    def counted(self, name, site, head, scopes, factor, finish):
        trace = self.trace
        bound = head.limit
        if site.dynamic:
            stop = self.ref(bound)
            if bound.width == 32:
                stop = self.fresh(f'zext i32 {stop} to i64')
        count = site.stop - site.start
        main = count - count % factor
        header = self.new_label()
        body = self.new_label() if site.dynamic else None
        latch, exit_ = self.new_label(), self.new_label()
        frame = self.open(head, header, site.start)
        if site.dynamic:
            self.ins(f'%l{header}.more = icmp ult i64 %l{header}.i, {stop}')
            self.branch(f'%l{header}.more', body, exit_)
            self.mark(body)
        for lane, scope in enumerate(scopes[:factor]):
            before = trace.before[id(scope)]
            after = trace.after[id(scope)]
            counter = Counter(header, lane, site.start)
            self.indices[name] = counter
            pos = len(self.lines)
            self.emit(before.position + 1, after.position)
            self.lines[pos:pos] = counter.definitions()
            del self.indices[name]
        outgoing = self.close(frame, after, header, latch, dynamic=site.dynamic)
        self.jump(latch)
        self.mark(latch)
        self.ins(f'%l{header}.next = add i64 %l{header}.i, {factor}')
        if site.dynamic:
            self.ins(f'br label %{header}' + BACKEDGE)
        else:
            self.ins(f'%l{header}.more = icmp ult i64 %l{header}.next, {site.start + main}')
            self.ins(f'br i1 %l{header}.more, label %{header}, label %{exit_}' + BACKEDGE)
        self.mark(exit_)
        if main < count:
            # Peel the exact last copies, with their original constant indices.
            tail = trace.before[id(scopes[main])]
            self.bind(tail, outgoing)
            self.emit(tail.position + 1, finish.position)
        else:
            self.bind(finish, outgoing)

    def retry(self, st, entry, finish):
        tested, condition = self.trace.tests[id(st)]
        failed, join = self.trace.failures[id(st)]
        header, latch, failure, done = [self.new_label() for _ in range(4)]
        frame = self.open(entry, header, 0)
        self.emit(entry.position + 1, tested.position)
        self.branch(self.ref(condition), latch, done)
        outgoing = self.close(frame, tested, header, latch)
        self.mark(latch)
        self.ins(f'%l{header}.next = add i64 %l{header}.i, 1')
        self.ins(f'%l{header}.more = icmp ult i64 %l{header}.next, {st.loop.stop}')
        self.ins(f'br i1 %l{header}.more, label %{header}, label %{failure}' + BACKEDGE)
        self.mark(failure)
        initial = self.pending.copy()
        self.bind(failed, outgoing)
        self.emit(failed.position + 1, self.trace.entries[join])
        self.pending = initial
        self.mark(done)
        self.bind(finish, outgoing)

    def function(self, graph):
        self.header(graph)
        if any(isinstance(i, Compute) and i.op == 'bounded_pow2' for i in graph.blocks[0].instructions):
            self.labels = 4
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

    planned = Counter(row['symbol'] for row in decisions if row['factor'])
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
        return dict(
            policy=mode.default,
            overrides=[dict(line=line, column=col, policy=p) for line, col, p in mode.sites],
            required=required,
            decisions=decisions,
            backedges=counts,
        )
    return dict(policy=mode, required=required, decisions=decisions, backedges=counts)
