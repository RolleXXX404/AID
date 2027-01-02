"""Fixed, inline groups of buffers. Project logical members before checking effects.

Every field has a separate checked resource identity. Only the public ABI
packs the group into a single pointer, and the callee never follows pointers
stored inside guest data.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

from syntax import Node, Note, Token, Type, spelling

LIMIT = 0x7FFF_FFFF


@dataclass(frozen=True, slots=True)
class Field:
    name: Token
    ty: Type
    offset: int

    @property
    def alignment(self):
        return self.ty.record.alignment if self.ty.record else self.ty.width // 8

    @property
    def size(self):
        return self.ty.size * (self.ty.record.size if self.ty.record else self.ty.width // 8)


@dataclass(frozen=True, slots=True)
class Layout:
    name: Token
    fields: tuple[Field, ...]
    size: int
    alignment: int


@dataclass(frozen=True, slots=True)
class Binding:
    name: Token
    layout: Layout
    mode: str
    first: int

    def projects(self):
        for field in self.layout.fields:
            mode = 'loan' if self.mode == 'loan' or field.ty.mode == 'loan' else 'edit'
            yield f'{self.name.s}.{field.name.s}', replace(field.ty, mode=mode)

    def project(self, token, member):
        for field in self.layout.fields:
            if field.name.s == member.s:
                return replace(token, s=f'{token.s}.{member.s}')
        labels = [f.name.s for f in self.layout.fields]
        member.fail(
            'E51',
            f'unknown workspace field {self.layout.name.s}.{member.s}',
            replacement=spelling(member.s, labels),
            notes=[Note(self.layout.name, 'buffers: ' + ', '.join(labels))],
        )


def parameters(proc):
    """Source arguments in order. Each group consumes its expanded fields once."""
    groups = {g.first: g for g in proc.workspaces}
    i = 0
    while i < len(proc.params):
        if group := groups.get(i):
            yield group.name.s, group
            i += len(group.layout.fields)
        else:
            token, ty = proc.params[i]
            yield token.s, ty
            i += 1


def parse_layout(parser):
    parser.take('workspace')
    name = parser.name()
    parser.unique(name)
    parser.take('{')
    fields = []
    names = set()
    cursor = 0
    alignment = 1
    while parser.cur.s != '}':
        key = parser.name()
        if key.s == '_' or key.s in names:
            key.fail('E11', 'expected a unique workspace field')
        names.add(key.s)
        if len(fields) >= 64:
            key.fail('E04', 'expected at most 64 workspace buffers')
        parser.take(':')
        token = parser.cur
        mode = parser.take().s if token.s in ('loan', 'edit') else 'edit'
        if parser.cur.s != 'buffer':
            parser.cur.fail('E04', 'workspace members must be fixed buffers')
        _, ty = parser.param_type(key)
        if not ty.buffer:
            token.fail('E04', 'expected a fixed buffer type')
        parser.take(';')
        field = Field(key, replace(ty, mode=mode), 0)
        offset = (cursor + field.alignment - 1) // field.alignment * field.alignment
        alignment = max(alignment, field.alignment)
        cursor = offset + field.size
        if cursor > LIMIT:
            key.fail('E04', 'workspace exceeds the addressable byte limit')
        fields.append(replace(field, offset=offset))
    parser.take('}')
    if not fields:
        name.fail('E04', 'workspace needs a buffer')
    size = (cursor + alignment - 1) // alignment * alignment
    if size > LIMIT:
        name.fail('E04', 'workspace alignment exceeds the addressable byte limit')
    parser.workspaces[name.s] = Layout(name, tuple(fields), size, alignment)


def parameter(parser, name, qualifier):
    layout = parser.workspaces[parser.take().s]
    if not qualifier or qualifier.s not in ('loan', 'edit'):
        name.fail('E94', 'workspace requires loan or edit')
    if qualifier.s == 'edit' and not any(field.ty.writable for field in layout.fields):
        name.fail('E94', 'read-only workspace requires loan')
    return name, Binding(name, layout, qualifier.s, 0)


def bind(parser, arguments, fn):
    names = set()
    logical = []
    signature = []
    for token, value in arguments:
        if token.s in names:
            token.fail('E11', 'duplicate parameter')
        names.add(token.s)
        if isinstance(value, Binding):
            group = replace(value, first=len(logical))
            parser.groups[token.s] = group
            signature.append(group)
            for key, ty in group.projects():
                logical.append((replace(token, s=key), ty))
        else:
            signature.append(None)
            logical.append((token, value))
    if parser.groups:
        parser.group_signatures[fn.s] = tuple(signature)
    return logical


def effects(groups, items):
    out = []
    for op, token, code in items:
        group = groups.get(token.s)
        if group is None:
            out.append((op, token, code))
            continue
        if op.s not in ('read', 'write') or op.s == 'write' and group.mode != 'edit':
            token.fail('E94', 'workspace access is incompatible with its borrow')
        for key, ty in group.projects():
            if op.s == 'read' or ty.writable:
                out.append((op, replace(token, s=key), code))
    return out


def untouched(group, op, token):
    terms = [Node(op, 'unwritten', (replace(token, s=key),)) for key, ty in group.projects() if ty.writable]
    if not terms:
        token.fail('E71', 'unwritten requires an editable workspace')
    # Preserve the finite expression-depth budget for a wide group.
    while len(terms) > 1:
        terms = [
            Node(op, '&&', (terms[i], terms[i + 1])) if i + 1 < len(terms) else terms[i]
            for i in range(0, len(terms), 2)
        ]
    return terms[0]


def arguments(parser, name, args):
    formals = parser.group_signatures.get(name.s)
    if not formals:
        return args
    if len(args) != len(formals):
        name.fail('E77', f'expected {len(formals)} arguments including workspace borrows')
    result = []
    for expected, arg in zip(formals, args, strict=True):
        if expected is None:
            result.append(arg)
            continue
        mode = 'edit_ref' if expected.mode == 'edit' else 'reference'
        if arg.op != mode or len(arg.args) != 1:
            arg.t.fail('E77', 'workspace requires the matching explicit borrow')
        token = arg.args[0]
        actual = parser.groups.get(token.s)
        if (
            not actual
            or actual.layout != expected.layout
            or (expected.mode == 'edit' and actual.mode != 'edit')
        ):
            token.fail('E77', 'expected the same workspace declaration and compatible access')
        for key, ty in replace(actual, mode=expected.mode).projects():
            result.append(Node(arg.t, 'edit_ref' if ty.writable else 'reference', (replace(token, s=key),)))
    return result


def pack(proc, row):
    """Convert a name-indexed result to the public representation."""
    if not proc.workspaces:
        return row
    out = dict(row)
    for group in proc.workspaces:
        values = {}
        for field in group.layout.fields:
            k = field.name.s
            key = f'{group.name.s}.{k}'
            if key in out:
                values[k] = out.pop(key)
        if values:
            out[group.name.s] = values
    return out


def bundle_args(proc, values):
    groups = {item.first: item for item in proc.workspaces}
    args = []
    i = 0
    while i < len(proc.params):
        if group := groups.get(i):
            args.append({f.name.s: values[i + k] for k, f in enumerate(group.layout.fields)})
            i += len(group.layout.fields)
        else:
            args.append(values[i])
            i += 1
    return args


def expand_args(proc, values):
    groups = {item.first: item for item in proc.workspaces}
    size = len(proc.params) - sum(len(g.layout.fields) - 1 for g in groups.values())
    if not isinstance(values, list) or len(values) != size:
        raise ValueError(f'expected JSON array of {size} arguments')
    expanded = []
    for value in values:
        group = groups.get(len(expanded))
        if group:
            keys = [field.name.s for field in group.layout.fields]
            if not isinstance(value, dict) or set(value) != set(keys):
                raise ValueError(f'expected fields of {group.layout.name.s}: {", ".join(keys)}')
            expanded.extend(value[k] for k in keys)
        else:
            expanded.append(value)
    return expanded
