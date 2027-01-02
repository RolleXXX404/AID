"""Representation checks at the boundary of the Python Core verifier.

Dataclass annotations do not enforce types. In particular True == 1 and
32.0 == 32, including inside keys of SSA maps and nested tuples. Reject a
noncanonical operand before comparing, hashing or formatting it. Semantic
checks (dominance, ranges, effects, ownership) remain in flowcheck.
"""

from __future__ import annotations

from dataclasses import replace
from types import MappingProxyType
from syntax import MAX_DEPTH, NUMBERS

from flow import (
    Block,
    Branch,
    Change,
    Checked,
    Compute,
    Finish,
    Graph,
    Jump,
    LoanRef,
    Slice,
    Phi,
    Ref,
    Repeat,
    Step,
    ScalarPhi,
    Stage,
    Store,
    Walk,
)
from syntax import Domain, IDENT, Member, Node, Procedure, Record, Token, Type


class InvalidGraph(RuntimeError):
    """The compiler produced a graph that fails independent verification."""


def require(condition, message):
    if not condition:
        raise InvalidGraph(message)


def token(t):
    return (
        type(t) is Token
        and type(t.s) is str
        and bool(t.s)
        and type(t.line) is int
        and t.line > 0
        and type(t.col) is int
        and t.col > 0
        and (t.spelling is None or type(t.spelling) is str)
    )


def name(key):
    return type(key) is str and IDENT.fullmatch(key) is not None


def identifier(t):
    return token(t) and name(t.s)


def pairs(items):
    return type(items) is tuple and all(type(pair) is tuple and len(pair) == 2 for pair in items)


def integer(width):
    return type(width) is int and width in (32, 64)


def scalar(width):
    return type(width) is int and width in (1, 32, 64)


def check_domain(domain, width):
    if domain is None:
        return
    require(
        type(domain) is Domain
        and identifier(domain.name)
        and type(domain.kind) is str
        and domain.kind in ('enum', 'error', 'address', 'value', 'signed', 'float')
        and integer(width)
        and integer(domain.width)
        and domain.width == width
        and name(domain.member)
        and type(domain.low) is int
        and type(domain.high) is int
        and pairs(domain.variants),
        'invalid domain base type',
    )
    if domain.kind in ('signed','float'):
        require(domain == NUMBERS.get(domain.name.s), 'invalid numeric type')
        return
    if domain.value_class:
        require(not domain.variants and 0 <= domain.low <= domain.high < 1 << width, 'invalid value class')
        return
    if domain.address:
        require(not domain.variants, 'unexpected address variants')
        return
    rows = domain.variants
    require(
        rows
        and all(identifier(key) and type(k) is int and 0 <= k < 1 << width for key, k in rows)
        and len({key.s for key, _ in rows}) == len(rows)
        and len({k for _, k in rows}) == len(rows),
        'invalid or empty domain',
    )


class Representation:
    """One nominal definition per name during a single verifier pass."""

    __slots__ = ('domains','projections')

    def __init__(self):
        self.domains = {}
        self.projections = set()

    def resource(self, key):
        return name(key) or type(key) is str and key in self.projections

    def resource_token(self, t):
        return token(t) and self.resource(t.s)

    def check_workspaces(self, proc):
        """Recompute every offset and logical member from its typed extent."""
        from workspaces import Binding, Field, Layout

        used = set()
        layouts = {}
        end = 0
        expected = {}
        for group in proc.workspaces:
            require(
                type(group) is Binding and identifier(group.name) and group.name.s not in used
                and group.mode in ('loan','edit') and type(group.first) is int and group.first >= end
                and type(group.layout) is Layout,
                'invalid workspace argument',
            )
            used.add(group.name.s)
            layout = group.layout
            require(
                identifier(layout.name) and type(layout.fields) is tuple and 1 <= len(layout.fields) <= 64
                and type(layout.size) is int and type(layout.alignment) is int
                and layouts.setdefault(layout.name.s,layout) == layout,
                'invalid workspace layout',
            )
            end = group.first + len(layout.fields)
            require(end <= len(proc.params), 'truncated workspace')
            cursor, alignment = 0, 1
            for i, member in enumerate(layout.fields,group.first):
                require(type(member) is Field and identifier(member.name) and member.name.s!='_'
                        and type(member.offset) is int, 'invalid workspace field')
                self.layout(member.ty)
                ty = member.ty
                require(ty.buffer and ty.mode in ('loan','edit'), 'invalid workspace buffer')
                align = ty.record.alignment if ty.record else ty.width//8
                size = ty.size * (ty.record.size if ty.record else ty.width//8)
                alignment = max(alignment,align)
                cursor = (cursor+align-1) & -align
                require(cursor == member.offset, 'invalid workspace member offset')
                cursor += size
                key = group.name.s+'.'+member.name.s
                require(key not in self.projections, 'duplicate workspace member')
                self.projections.add(key)
                expected[i] = key, replace(ty,mode='loan') if group.mode=='loan' else ty
            require(
                layout.alignment == alignment and layout.size == (cursor+alignment-1) & -alignment
                and layout.size <= 0x7fff_ffff
                and (group.mode=='loan' or any(f.ty.writable for f in layout.fields)),
                'invalid workspace extent or access',
            )
        for i,(ident,ty) in enumerate(proc.params):
            require(
                (ident.s,ty) == expected[i] if i in expected else identifier(ident) and ident.s not in used,
                'invalid logical workspace member',
            )

    def domain(self, domain, width):
        if domain is None:
            return
        require(
            type(domain) is Domain and type(domain.name) is Token and type(domain.name.s) is str,
            'invalid domain name',
        )
        key = ('number', domain.name.s) if domain.kind in ('signed','float') else domain.name.s
        previous = self.domains.get(key)
        if previous is domain:
            # The frozen definition is known. Its use still has to match.
            require(integer(width) and domain.width == width, 'wrong domain width')
            return
        check_domain(domain, width)
        require(previous is None or previous == domain, 'conflicting definitions of one domain')
        self.domains[key] = domain

    def layout(self, ty):
        require(
            type(ty) is Type
            and type(ty.kind) is str
            and (scalar(ty.width) if ty.kind == 'int' else integer(ty.width))
            and type(ty.size) is int
            and type(ty.buffer) is bool
            and 1 <= ty.size <= (0x7fff_ffff // 4 if ty.buffer else 64)
            and (ty.kind not in ('int', 'signal') or ty.size == 1),
            'invalid parameter layout',
        )
        require(
            ty.mode is None
            or (ty.kind == 'view' and ty.mode in ('own', 'loan', 'edit'))
            or (ty.kind in ('slot', 'receipt') and ty.mode == 'own'),
            'invalid access mode',
        )
        self.domain(ty.domain, ty.width)
        if ty.buffer:
            require(ty.kind == 'view' and ty.mode is not None
                    and (ty.record is None or (type(ty.record) is Record and ty.block and type(ty.record.size) is int))
                    and ty.size*(ty.record.size if ty.record else ty.width//8) <= 0x7fff_ffff,
                    'invalid buffer extent')
        require(
            type(ty.block) is bool
            and (not ty.block or (ty.kind == 'view' and (ty.mode in ('loan','edit') or ty.buffer)
                                  and ty.record is not None)),
            'invalid record block',
        )
        require(ty.domain is None or ty.kind == 'int'
                or ty.kind == 'view' and not ty.record and ty.domain.kind in ('signed','float'), 'wrong parameter domain')
        rec = ty.record
        if rec is None:
            return
        require(
            type(rec) is Record
            and identifier(rec.name)
            and ty.kind in ('slot', 'view', 'receipt')
            and type(rec.fields) is tuple
            and 1 <= len(rec.fields) <= 64
            and (ty.block or len(rec.fields) == ty.size)
            and type(rec.fixed) is bool
            and type(rec.size) is int
            and type(rec.alignment) is int
            and type(rec.padding) is tuple
            and all(type(p) is int for p in rec.padding),
            'malformed record layout',
        )
        if rec.fixed:
            require(
                rec.alignment in (4, 8, 16, 32, 64)
                and 0 < rec.size <= 4096
                and rec.size % rec.alignment == 0,
                'invalid fixed record layout',
            )
        offset, align, gaps = 0, 4, []
        fields = set()
        for f in rec.fields:
            require(
                type(f) is Member
                and identifier(f.name)
                and f.name.s != '_'
                and f.name.s not in fields
                and integer(f.width)
                and type(f.offset) is int,
                'invalid record field layout',
            )
            fields.add(f.name.s)
            self.domain(f.domain, f.width)
            size = f.width // 8
            start = f.offset if rec.fixed else (offset + size - 1) // size * size
            require(
                offset <= start <= 4096 and not start % size,
                'unaligned or overlapping field in record layout',
            )
            require(f.offset == start, 'misplaced record field')
            gaps.extend(range(offset, start, 4))
            offset, align = start + size, max(align, size)
        total = rec.size if rec.fixed else (offset + align - 1) // align * align
        require(offset <= total and rec.alignment >= align, 'truncated record layout')
        gaps.extend(range(offset, total, 4))
        require(
            (rec.size, rec.alignment, rec.padding, ty.width)
            == (total, rec.alignment if rec.fixed else align, tuple(gaps), align * 8),
            'invalid record layout',
        )

    def signature(self, proc):
        require(type(proc) is Procedure and identifier(proc.name), 'invalid procedure identity')
        require(
            not proc.name.s.startswith('__')
            and proc.name.s not in ('memset', 'memcpy', 'memmove', 'memcmp', 'bzero', 'bcopy', 'bcmp'),
            'reserved runtime symbol',
        )
        require(type(proc.internal) is bool and scalar(proc.result), 'invalid procedure result')
        require(type(proc.effectful) is bool and (not proc.effectful or proc.internal),
                'invalid internal procedure mode')
        require(type(proc.fp) is bool, 'invalid FP profile')
        require(type(proc.compute) is bool, 'invalid compute profile')
        self.domain(proc.returns, proc.result)
        param = token if proc.workspaces else identifier
        require(
            type(proc.params) in (list, tuple)
            and type(proc.workspaces) is tuple
            and all(type(row) is tuple and len(row) == 2 and param(row[0]) for row in proc.params),
            'invalid parameter',
        )
        if proc.workspaces:
            self.check_workspaces(proc)
        for _, ty in proc.params:
            self.layout(ty)
        require(
            type(proc.effects) in (list, tuple)
            and all(
                type(row) is tuple and len(row) == 3 and identifier(row[0]) and self.resource_token(row[1])
                for row in proc.effects
            ),
            'invalid effect',
        )
        require(type(proc.write_fields) is MappingProxyType, 'invalid field write set')
        if proc.write_fields:
            writes = {n.s for op, n, _ in proc.effects if op.s == 'write'}
            params = {name.s: ty for name, ty in proc.params}
            for root, fields in proc.write_fields.items():
                require(type(root) is str and root in writes and root in params, 'undeclared field write set')
                ty = params[root]
                require(
                    ty.writable and ty.record is not None and not ty.block and not ty.buffer
                    and type(fields) is frozenset and fields
                    and all(type(i) is int and 0 <= i < len(ty.record.fields) for i in fields),
                    'invalid record write set',
                )
        require(
            proc.order is None or (type(proc.order) is tuple and all(map(identifier, proc.order))),
            'invalid resolution order',
        )
        require(
            type(proc.aliases) in (dict, MappingProxyType)
            and all(name(a) and self.resource(b) for a, b in proc.aliases.items()),
            'invalid resource alias',
        )
        for contracts in (proc.requires, proc.ensures):
            require(
                type(contracts) is tuple and all(type(n) is Node for n in contracts),
                'invalid contract list',
            )
        require(type(proc.slices) in (dict, MappingProxyType), 'invalid slice table')
        for alias, item in proc.slices.items():
            require(name(alias) and type(item) is tuple and len(item)==2 and self.resource(item[0]),
                    'invalid slice binding')
            self.layout(item[1])

    def reference(self, ref):
        require(
            type(ref) is Ref
            and type(ref.key) in (int, str)
            and type(ref.width) is int
            and ref.width in (1, 32, 64),
            'invalid scalar reference',
        )
        if ref.domain is not None:
            self.domain(ref.domain, ref.width)

    def instruction(self, inst):
        kind = type(inst)
        if kind is Compute:
            require(type(inst.op) is str, 'invalid opcode')
            require(
                type(inst.args) is tuple and (inst.resource is None or self.resource(inst.resource)),
                'invalid operands',
            )
            require(
                pairs(inst.spans) and all(type(a) is int and type(b) is int for a, b in inst.spans),
                'invalid field spans',
            )
            self.reference(inst.result)
            for ref in inst.args:
                if type(ref) is LoanRef:
                    require(
                        inst.op == 'call' and self.resource_token(ref.token) and self.resource(ref.resource)
                        and type(ref.mutable) is bool,
                        'invalid loan operand',
                    )
                    if ref.row is not None:
                        self.reference(ref.row)
                else:
                    self.reference(ref)
            if inst.tested is not None:
                require(type(inst.tested) is Domain, 'invalid membership domain')
        elif kind is Phi or kind is ScalarPhi:
            if kind is Phi:
                require(name(inst.slot) and type(inst.index) is int, 'invalid field phi')
            else:
                require(type(inst.name) is str and inst.name, 'invalid scalar phi')
            self.reference(inst.result)
            require(pairs(inst.incoming), 'invalid phi inputs')
            for label, ref in inst.incoming:
                require(type(label) is str, 'invalid phi predecessor')
                self.reference(ref)
        elif kind is Walk:
            require(token(inst.index) and type(inst.predecessor) is str and type(inst.maximum) is int,
                    'invalid counted region')
            self.reference(inst.result)
            self.reference(inst.count)
            require(type(inst.carried) is tuple, 'invalid carried values')
            require(type(inst.invariants) is tuple and all(type(n) is Node for n in inst.invariants)
                    and pairs(inst.captures), 'invalid induction obligations')
            for key, ref in inst.captures:
                require(name(key),'invalid captured name')
                self.reference(ref)
            for item in inst.carried:
                require(type(item) is tuple and len(item)==3 and name(item[0]), 'invalid carried name')
                self.reference(item[1])
                self.reference(item[2])
        elif kind is Slice:
            require(self.resource(inst.source) and name(inst.name) and inst.token.s in ('slice','slice_mut'),
                    'invalid slice operation')
            self.reference(inst.offset)
        elif kind is Change:
            require(
                name(inst.op)
                and self.resource(inst.source)
                and (inst.name is None or name(inst.name))
                and self.resource(inst.resource),
                'invalid ownership transition',
            )
        elif kind is Store or kind is Stage:
            if kind is Store:
                require(self.resource(inst.resource) and self.resource(inst.via), 'invalid store provenance')
                if inst.row is not None:
                    self.reference(inst.row)
            else:
                require(
                    name(inst.slot) and (inst.via is None or name(inst.via)), 'invalid stage provenance'
                )
            require(type(inst.index) is int, 'invalid field index')
            self.reference(inst.value)
        else:
            raise InvalidGraph('unexpected instruction')
        require(token(inst.token), 'invalid instruction location')

    def terminator(self, end):
        kind = type(end)
        if kind in (Repeat, Step):
            require((kind is Step or type(end.target) is str) and type(end.header) is str and type(end.updated) is tuple,
                    'invalid counted latch')
            for value in end.updated:
                self.reference(value)
        elif kind is Jump:
            require(type(end.target) is str, 'invalid jump target')
        elif kind is Branch:
            self.reference(end.condition)
            require(type(end.yes) is str and type(end.no) is str, 'invalid branch targets')
            require(pairs(end.proof_uses) and len(end.proof_uses) <= 2 * MAX_DEPTH, 'invalid predicate uses')
            for predicate, word in end.proof_uses:
                self.reference(predicate)
                self.reference(word)
                require(predicate.width == 1 and type(predicate.key) is str and integer(word.width)
                        and type(word.key) is str, 'expected a predicate and its scalar definition')
            count = len(end.proof_uses)
            require(type(end.proof_edges) is tuple and len(end.proof_edges) == (2 if count else 0),
                    'invalid predicate edges')
            if count:
                used = set()
                for row in end.proof_edges:
                    require(pairs(row) and len(row) <= MAX_DEPTH, 'invalid edge requests')
                    for index, bit in row:
                        require(type(index) is int and 0 <= index < count and type(bit) is bool,
                                'invalid edge request')
                        used.add(index)
                    require(len(set(row)) == len(row), 'repeated edge request')
                require(len(used) == count, 'unused predicate reference')
        elif kind is Checked:
            require(
                name(end.op) and type(end.failure) is str and type(end.success) is str,
                'invalid checked arithmetic',
            )
            for ref in (end.left, end.right, end.result):
                self.reference(ref)
        elif kind is Finish:
            self.reference(end.result)
            require(
                name(end.op)
                and (end.slot is None or name(end.slot))
                and pairs(end.actions)
                and all(name(op) and name(key) for op, key in end.actions)
                and type(end.via) is tuple
                and all(map(name, end.via)),
                'invalid endpoint decisions',
            )
        else:
            raise InvalidGraph('missing terminator')
        require(token(end.token), 'invalid terminator location')

    def graph(self, graph):
        require(type(graph) is Graph and type(graph.blocks) is tuple, 'invalid graph')
        for block in graph.blocks:
            require(
                type(block) is Block and type(block.label) is str and type(block.instructions) is tuple,
                'invalid block',
            )
            for inst in block.instructions:
                self.instruction(inst)
            self.terminator(block.end)
