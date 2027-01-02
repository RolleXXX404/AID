"""Small-step-free source evaluator on JSON snapshots, independent of LLVM."""

import operator
import signedmath as sm
import floatmath as fm
import casts
from copy import deepcopy

from syntax import MAX_CALL_DEPTH, WRAPPING


OPS = {
    '+': operator.add,
    '-': operator.sub,
    '*': operator.mul,
    '/': operator.floordiv,
    '%': operator.mod,
    '<<': operator.lshift,
    '>>': operator.rshift,
    '|': operator.or_,
    '^': operator.xor,
    '&': operator.and_,
    '==': operator.eq,
    '!=': operator.ne,
    '>': operator.gt,
    '<': operator.lt,
    '>=': operator.ge,
    '<=': operator.le,
}
CHECK = {'add_checked': operator.add, 'sub_checked': operator.sub, 'mul_checked': operator.mul}
CHECK.update(offset_checked=operator.add, distance_checked=operator.sub)
CHECK.update(div_checked=operator.floordiv, rem_checked=operator.mod)


def valid(x, width):
    return type(x) is int and 0 <= x < (1 << width)


def scalar(value, ty, *, output_row=False):
    if ty.width == 1:
        if type(value) is not bool:
            raise ValueError('expected bool (true or false)')
        return value
    if fm.real(ty.domain):
        return fm.unpack(fm.pack(value, ty.width), ty.width)
    if sm.signed(ty.domain):
        if type(value) is not int or not ty.domain.accepts(value):
            raise ValueError(f'expected i{ty.width}')
        return value
    if ty.domain and isinstance(value, str):
        labels = {ty.domain.label(n): n for _, n in ty.domain.variants}
        value = labels.get(value)
    if not valid(value, ty.width) or (
        ty.domain and not ty.domain.address and not output_row and not ty.domain.label(value)
    ):
        raise ValueError(f'expected {ty.domain.name.s if ty.domain else f"u{ty.width}"}')
    return value


def run(module, name, args, *, store_values=False, collect_events=True):
    name = module.resolve(name)
    if name not in module.exports:
        raise ValueError(f'no procedure {name!r}')
    proc = module.exports[name]
    if proc.workspaces:
        from workspaces import expand_args, pack
        args = expand_args(proc, args)
    result = _invoke(module, name, args, store_values=store_values, collect_events=collect_events)
    if proc.workspaces and 'objects' in result:
        result['objects'] = pack(proc, result['objects'])
    return fm.external(result) if module.exports[name].fp else result


def _invoke(module, name, args, *, store_values=False, collect_events=True):
    """Run one checked call tree without nesting the host stack across calls."""
    if store_values and not collect_events:
        raise ValueError('store values require event collection')
    stack = [_Activation(module, name, args, store_values, collect_events).evaluate()]
    call_limit = module.procs[name].call_limit
    response = None
    work = 0
    while stack:
        try:
            target, actual = stack[-1].send(response)
        except StopIteration as finished:
            stack.pop()
            response = finished.value
            continue
        # A suspended caller has already evaluated its arguments. Resume it
        # at the call site, never by replaying the enclosing expression.
        work += 1
        if len(stack) > MAX_CALL_DEPTH or work > call_limit:
            raise AssertionError('execution exceeded the verified call budget')
        stack.append(_Activation(module, target, actual, store_values, collect_events, borrowed=True).evaluate())
        response = None
    return response


class _Activation:
    """One suspended procedure. Visitors borrow the frame without capturing themselves."""

    __slots__ = ('module', 'proc', 'env', 'slots', 'receipts', 'fields', 'events', 'observations', 'types',
                 'store_values', 'slices')

    def __init__(self, module, name, args, store_values=False, collect_events=True, *, borrowed=False):
        if name not in module.procs:
            raise ValueError(f'no procedure {name!r}')
        p = module.procs[name]

        if not isinstance(args, list) or len(args) != len(p.params):
            raise ValueError(f'expected JSON array of {len(p.params)} arguments')
        self.module = module
        self.proc = p
        self.store_values = store_values
        self.slices = {}
        self.env, self.slots, self.receipts = {}, {}, {}
        self.fields, self.events, self.observations = {}, [] if collect_events else None, {}
        self.types = {param.s: ty for param, ty in p.params}
        if borrowed:
            self.bind_call(args)
        else:
            self.bind(args)

    def bind_call(self, args):
        """A child borrows from its suspended parent's private, typed snapshot.

        Full input validation and detachment happen at every invocation root,
        including direct _invoke of an internal helper during witness replay.
        No external list enters this path. The checker has established nominal
        layout, extent, lifetime and non-overlap before lowering the call.
        """
        if not self.proc.internal:
            raise AssertionError('external procedure used as a helper')
        for (param, ty), arg in zip(self.proc.params, args, strict=True):
            if ty.kind == 'int':
                arg = scalar(arg, ty)
            elif ty.kind != 'view' or ty.mode not in ('loan', 'edit'):
                raise AssertionError('invalid internal argument mode')
            elif ty.record and not ty.block:
                if not isinstance(arg, dict):
                    raise AssertionError('expected a borrowed record')
            elif not isinstance(arg, list) or len(arg) != ty.size:
                raise AssertionError('invalid borrowed extent')
            self.env[param.s] = arg

    def root(self, name):
        return self.proc.aliases.get(name, name)

    def region(self, name):
        root = self.root(name)
        return self.slices.get(root, (root, 0, None))

    def bind(self, args):
        p = self.proc
        mutable = False
        owners = {}
        exclusive = {key for group in p.workspaces if not p.internal and group.mode=='edit'
                     for key,_ in group.projects()}
        for (param, ty), arg in zip(p.params, args, strict=True):
            if type(arg) not in (int, str, bool):
                mutable = True
            if ty.kind in ('slot', 'receipt', 'view') and isinstance(arg, (dict, list)):
                # Check the objects supplied by the caller before copying.
                # An edit of one element also conflicts with a block loan.
                if ty.block and isinstance(arg, list):
                    if len(arg) != ty.size:
                        raise ValueError(f'invalid input for {param.s}: expected {ty.size} records')
                    parts = (arg, *arg)
                elif ty.kind != 'view' and isinstance(arg, dict):
                    parts = (arg, arg.get('row'))
                else:
                    parts = (arg,)
                for obj in parts:
                    if not isinstance(obj, (dict, list)):
                        continue
                    if id(obj) in owners and (
                        ty.kind != 'view' or ty.writable or param.s in exclusive or owners[id(obj)][1] != 'view'
                    ):
                        raise ValueError(f'{param.s} aliases {owners[id(obj)][0]}')
                    owners[id(obj)] = param.s, 'edit' if param.s in exclusive else ty.mode if ty.writable else ty.kind
        # Normalize each typed snapshot independently. An f32 conversion
        # must not round another parameter, nor can a store edit a supplied
        # observation sequence. Keep sharing within one composite snapshot.
        snapshot = tuple(deepcopy(value) for value in args) if mutable else tuple(args)
        for (param, ty), arg in zip(p.params, snapshot, strict=True):
            key = param.s
            if ty.kind == 'signal' and isinstance(arg, dict) and set(arg) == {'reads'}:
                if not isinstance(arg['reads'], list) or not all(valid(v, ty.width) for v in arg['reads']):
                    raise ValueError(f'{key}: expected a sequence of u{ty.width} observations')
                self.observations[key] = iter(arg['reads'])
                ok = True
            elif ty.kind in ('int', 'signal'):
                try:
                    arg = scalar(arg, ty)
                except ValueError as ex:
                    raise ValueError(f'invalid input for {key}: {ex}') from ex
                ok = True
            else:
                row = arg
                if ty.kind in ('slot', 'receipt'):
                    cursor = 'tail' if ty.kind == 'slot' else 'head'
                    if (
                        type(arg) is not dict
                        or set(arg) != {'row', cursor, 'next'}
                        or not valid(arg[cursor], 32)
                        or not valid(arg['next'], 32)
                    ):
                        raise ValueError(f'{key}: expected {ty.kind} with row, {cursor} and next')
                    row = arg['row']
                    records = self.slots if ty.kind == 'slot' else self.receipts
                    records[key] = arg
                if ty.record:
                    items = row if ty.block else [row]
                    names = {m.name.s for m in ty.record.fields}
                    ok = (
                        isinstance(items, list)
                        and len(items) == (ty.size if ty.block else 1)
                        and all(isinstance(item, dict) and set(item) == names for item in items)
                    )
                    if ok:
                        for item in items:
                            for m in ty.record.fields:
                                item[m.name.s] = scalar(item[m.name.s], m, output_row=ty.kind == 'slot')
                elif fm.real(ty.domain):
                    ok = isinstance(row, list) and len(row) == ty.size
                    if ok:
                        row[:] = [scalar(x, ty) for x in row]
                else:
                    ok = (
                        isinstance(row, list)
                        and len(row) == ty.size
                        and all((type(x) is int and ty.domain.accepts(x))
                                if sm.signed(ty.domain) else valid(x, ty.width) for x in row)
                    )
            if not ok:
                raise ValueError(f'invalid input for {key}: {ty}')
            self.env[key] = arg

    def expr(self, n):
        op, a = n.op, n.args
        if op == 'choice':
            binder, subject, _, tree = a
            if binder:
                self.env[binder.s] = yield from self.expr(subject)
            result = yield from self.expr(tree)
            if binder:
                del self.env[binder.s]
            return result
        if op == 'select':
            condition = yield from self.expr(a[0])
            return (yield from self.expr(a[1] if condition else a[2]))
        if op == 'either':
            left = yield from self.expr(a[0])
            right = yield from self.expr(a[1])
            return left or right
        if op == 'call':
            actual = []
            references = {}
            for arg, (formal, _) in zip(a, self.module.procs[n.t.s].params, strict=True):
                if arg.op in ('reference', 'edit_ref'):
                    key, start, count = self.region(arg.args[0].s)
                    value = self.env[key]
                    row = len(arg.args) == 2
                    if row:
                        index = yield from self.expr(arg.args[1])
                        if not 0 <= index < (len(value) if count is None else count):
                            raise AssertionError('unproved record projection')
                        start += index
                        actual.append(value[start])
                    else:
                        actual.append(value if count is None else value[start:start+count])
                    references[formal.s] = key, start, count, row
                else:
                    actual.append((yield from self.expr(arg)))
            called = yield (n.t.s, actual)
            for name, updated in called.get('objects', {}).items():
                key, start, count, row = references[name]
                if row:
                    self.env[key][start] = updated
                elif count is None:
                    self.env[key] = updated
                else:
                    self.env[key][start:start+count] = updated
            if self.events is None:
                return called['result']
            for event in called['events']:
                if event[0] in ('loan', 'edit', 'end', 'drop'):
                    # These local names end inside the callee. Only its
                    # actual memory operations belong to the caller trace.
                    continue
                if event[0] not in ('read', 'store'):
                    raise AssertionError('unexpected internal effect')
                key, start, count, row = references[event[1]]
                if not row and count is None and key == event[1]:
                    self.events.append(event)
                    continue
                if row:
                    self.events.append([event[0], key, start, *event[2:]])
                    continue
                position = event[2] if count is None else event[2] + start
                self.events.append([event[0], key, position, *event[3:]])
            return called['result']
        if op == 'to_int':
            result = casts.fit((yield from self.expr(a[0])), a[1])
            if result is None:
                raise AssertionError('unproved integer conversion')
            return result
        if op == 'to_float':
            value = yield from self.expr(a[0])
            w = a[1].width
            bits = fm.rounded(abs(value), 1, w, negative=value<0) if type(value) is int else fm.pack(value, w)
            return fm.unpack(bits,w)
        if op in fm.FUNCTIONS or (op=='neg' and fm.real(self.module.numbers.get(id(n)))):
            w = self.module.widths[id(a[0])]
            bits = fm.pack((yield from self.expr(a[0])), w)
            out = fm.evaluate(op,w,bits)
            return out if op in fm.PREDICATES else fm.unpack(out,w)
        if op in ('lit','real','const') and fm.real(self.module.numbers.get(id(n))):
            w = self.module.widths[id(n)]
            if op == 'real':
                bits = fm.decimal(a[0], w)
            elif op == 'lit':
                bits = fm.literal_integer(a[0], w, negative_zero=n.t.s=='-' and not a[0])
            else:
                bits = a[0].value
            return fm.unpack(bits, w)
        if op == 'neg':
            return -(yield from self.expr(a[0]))
        if op == 'lit':
            return a[0]
        if op == 'const':
            return bool(a[0].value) if a[0].width == 1 else a[0].value
        if op == '!':
            return not (yield from self.expr(a[0]))
        if op in ('in', '!in'):
            value = yield from self.expr(a[0])
            return (a[1] <= value <= a[2]) == (op == 'in')
        if op in ('is', '!is'):
            value = yield from self.expr(a[0])
            return a[1].accepts(value) == (op == 'is')
        if op in ('code', 'raw', 'wrap', 'unbox'):
            return (yield from self.expr(a[0]))
        if op == 'name':
            return self.env[n.t.s]
        if op == 'bits':
            value = yield from self.expr(a[0])
            return (value >> a[1]) & ((1 << a[2]) - 1)
        if op == 'field':
            base, _, field = a
            value = yield from self.expr(base)
            return (value >> field.start) & field.mask
        if op == 'pack':
            result = 0
            for field, rhs in a[1]:
                part = yield from self.expr(rhs)
                if not 0 <= part <= field.mask:
                    raise AssertionError('unchecked wire field overflow')
                result |= part << field.start
            return result
        if op == 'row_field':
            key, start, _ = self.region(n.t.s)
            index = start + (yield from self.expr(a[0]))
            field = self.types[key].field(a[1])
            if self.events is not None:
                self.events.append(['read', key, index, field])
            return self.env[key][index][field]
        if op in ('index', 'member'):
            key, start, _ = self.region(n.t.s)
            i = start + (yield from self.expr(a[0])) if op == 'index' else self.types[key].field(a[0])
            if self.events is not None:
                self.events.append(['read', key, i])
            if key in self.receipts:
                return self.receipts[key]['row'][i]
            return self.env[key][i]
        if op == 'acquire':
            if self.events is not None:
                self.events.append(['acquire', a[0].s])
            if a[0].s in self.observations:
                try:
                    return next(self.observations[a[0].s])
                except StopIteration:
                    raise ValueError(f'{a[0].s}: missing an acquire observation') from None
            return self.env[a[0].s]
        x = yield from self.expr(a[0])
        y = yield from self.expr(a[1])
        if fm.real(self.module.numbers.get(id(n))):
            w = self.module.widths[id(n)]
            return fm.unpack(fm.evaluate(op, w, fm.pack(x,w), fm.pack(y,w)), w)
        if sm.signed(self.module.numbers.get(id(n))):
            return sm.evaluate(op, x, y, self.module.widths[id(n)])
        if op in ('>>', '<<') and y >= self.module.widths[id(a[0])]:
            raise AssertionError('illegal shift reached')
        r = OPS[WRAPPING.get(op, op)](x, y)
        if op in WRAPPING or op == '<<':
            r &= (1 << self.module.widths[id(n)]) - 1
        if type(r) is int and not valid(r, self.module.widths[id(n)]):
            raise AssertionError('unchecked mathematical overflow')
        return r

    def block(self, body):
        for st in body:
            op, a = st.op, st.args
            if op in ('let', 'var', 'assign'):
                self.env[a[0].s] = yield from self.expr(a[1])
            elif op == 'slice':
                source, dest, offset, failure = a
                root, start, size = self.region(source.s)
                limit = self.types[root].size if size is None else size
                count = self.proc.slices[dest.s][1].size
                index = yield from self.expr(offset)
                if not 0 <= index <= limit - count:
                    if failure is None:
                        raise AssertionError('unproved slice bound')
                    return (yield from self.block(failure))
                self.slices[dest.s] = root, start + index, count
            elif op in ('move', 'drop'):
                if self.events is not None:
                    self.events.append([op, *[v.s for v in a]])
            elif op == 'borrow':
                source, dest, nested = a
                if self.events is not None:
                    self.events.append([st.t.s, source.s, dest.s])
                outer = set(self.env)
                result = yield from self.block(nested)
                if self.events is not None:
                    self.events.append(['end', dest.s])
                if result is not None:
                    return result
                for local in self.env.keys() - outer:
                    del self.env[local]
            elif op == 'walk':
                index, count, statements, limit, _ = a
                if limit is not None:
                    actual = self.env[limit.s]
                    if not 0 <= actual <= count:
                        raise AssertionError('unproved induction bound')
                    count = actual
                outer = set(self.env)
                previous = self.slices.copy()
                for pos in range(count):
                    self.env[index.s] = pos
                    result = yield from self.block(statements)
                    if result is not None:
                        return result
                    for local in self.env.keys() - outer:
                        del self.env[local]
                    self.slices = previous.copy()
            elif op == 'retry':
                attempts, _, exhausted = a
                outer = set(self.env)
                for step, _, condition in attempts:
                    result = yield from self.block(step)
                    if result is not None:
                        return result
                    again = yield from self.expr(condition)
                    for local in self.env.keys() - outer:
                        del self.env[local]
                    if not again:
                        break
                else:
                    return (yield from self.block(exhausted))
            elif op == 'scope':
                _, statements, skip = a
                if not skip:
                    outer = set(self.env)
                    result = yield from self.block(statements)
                    if result is not None:
                        return result
                    for local in self.env.keys() - outer:
                        del self.env[local]
            elif op == 'limit':
                if self.env[a[0].s] > a[1]:
                    raise AssertionError('unproven loop bound')
            elif op == 'fit':
                result = casts.fit((yield from self.expr(a[1])), a[2])
                if result is None:
                    return (yield from self.block(a[3]))
                self.env[a[0].s] = result
            elif op == 'checked':
                left = yield from self.expr(a[1])
                right = yield from self.expr(a[2])
                if sm.signed(self.module.numbers.get(id(a[1]))):
                    symbol = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/', 'rem': '%'}[st.t.s.split('_')[0]]
                    try:
                        self.env[a[0].s] = sm.evaluate(symbol, left, right, self.module.widths[id(a[1])])
                    except ArithmeticError:
                        return (yield from self.block(a[3]))
                    continue
                if st.t.s in ('div_checked', 'rem_checked') and not right:
                    return (yield from self.block(a[3]))
                v = CHECK[st.t.s](left, right)
                if not valid(v, self.module.widths[id(a[1])]):
                    return (yield from self.block(a[3]))
                self.env[a[0].s] = v
            elif op == 'guard':
                if not (yield from self.expr(a[0])):
                    return (yield from self.block(a[1]))
            elif op == 'if':
                outer = set(self.env)
                condition = yield from self.expr(a[0])
                result = yield from self.block(a[1] if condition else a[2])
                if result is not None:
                    return result
                # Scalars declared in an arm expire, but staged values survive.
                for local in self.env.keys() - outer:
                    del self.env[local]
            elif op == 'store':
                key, start, _ = self.region(a[0].s)
                ty = self.types[key]
                flat = a[1]
                if len(a) == 4:
                    row = yield from self.expr(a[3])
                    if not ty.buffer or not 0 <= row < ty.size:
                        raise AssertionError('unproved buffer store')
                    flat += row * (len(ty.record.fields) if ty.block else 1)
                index = ty.field(flat)
                value = yield from self.expr(a[2])
                if ty.block:
                    row = start + flat // len(ty.record.fields)
                    self.env[key][row][index] = value
                    if self.events is not None:
                        self.events.append(['store', key, row, index])
                else:
                    if start:
                        index += start
                    self.env[key][index] = value
                    if self.events is not None:
                        self.events.append(['store', key, index])
                if self.store_values:
                    self.events[-1].append(value)
            elif op == 'stage':
                self.fields[self.root(a[0].s), a[1]] = yield from self.expr(a[2])
            elif op == 'return':
                return (yield from self.expr(a[0]))
            else:
                actions = a[0] if op == 'finish' else ((st.t, a[0]),)
                r = yield from self.expr(a[1])
                for cmd, endpoint in actions:
                    op, key = cmd.s, self.root(endpoint.s)
                    if op == 'consume':
                        receipt = self.receipts[key]
                        receipt['head'] = receipt['next']
                        if self.events is not None:
                            self.events.append(['release', key, receipt['next']])
                    elif op == 'retain':
                        if self.events is not None:
                            self.events.append(['retain', key])
                    elif op == 'publish':
                        slot = self.slots[key]
                        for i in range(self.types[key].size):
                            field = self.types[key].field(i)
                            slot['row'][field] = self.fields[key, i]
                            if self.events is not None:
                                self.events.append(['write', key, field])
                        slot['tail'] = slot['next']
                        if self.events is not None:
                            self.events.append(['release', key, slot['next']])
                    elif op == 'cancel':
                        if self.events is not None:
                            self.events.append(['cancel', key])
                    else:
                        raise AssertionError(op)
                return r
        return None

    def evaluate(self):
        result = yield from self.block(self.proc.body)
        if result is None:
            raise AssertionError('unterminated procedure')
        out = dict(result=result, slots=self.slots)
        if self.events is not None:
            out['events'] = self.events
        objects = {name: self.env[name] for name, ty in self.types.items() if ty.writable}
        if self.proc.workspaces and not self.proc.internal:
            for group in self.proc.workspaces:
                if group.mode=='edit':
                    objects.update({key:self.env[key] for key,_ in group.projects()})
        if objects:
            out['objects'] = objects
        if self.proc.returns and self.proc.returns.value_class:
            out['value_class'] = self.proc.returns.name.s
        elif self.proc.returns and self.proc.returns.address:
            out['address_space'] = self.proc.returns.name.s
        elif self.proc.returns and not (sm.signed(self.proc.returns) or fm.real(self.proc.returns)):
            out['variant'] = self.proc.returns.label(result)
            if out['variant'] is None:
                raise AssertionError('undeclared return variant')
        if self.receipts:
            out['receipts'] = self.receipts
        return out
