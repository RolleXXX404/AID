"""Small-step-free source evaluator on JSON snapshots, independent of LLVM."""
import operator
from copy import deepcopy


OPS = {'+': operator.add, '-': operator.sub, '*': operator.mul, '<<': operator.lshift,
       '>>': operator.rshift, '|': operator.or_, '^': operator.xor, '&': operator.and_,
       '==': operator.eq, '!=': operator.ne, '>': operator.gt, '<': operator.lt,
       '>=': operator.ge, '<=': operator.le}
CHECK = {'add_checked': operator.add, 'sub_checked': operator.sub, 'mul_checked': operator.mul}


def valid(x, width):
    return type(x) is int and 0 <= x < (1 << width)


def run(module, name, args):
    if name not in module.procs:
        raise ValueError(f'no procedure {name!r}')
    p = module.procs[name]
    if not isinstance(args, list) or len(args) != len(p.params):
        raise ValueError(f'expected JSON array of {len(p.params)} arguments')
    env, slots, fields, events = {}, {}, {}, []
    for (param, ty), arg in zip(p.params, deepcopy(args)):
        key = param.s
        if ty.kind in ('int', 'signal'):
            ok = valid(arg, ty.width)
        else:
            row = arg
            if ty.kind == 'slot':
                if (type(arg) is not dict or set(arg) != {'row', 'tail', 'next'}
                        or not valid(arg['tail'], 32) or not valid(arg['next'], 32)):
                    raise ValueError(f'{key}: expected slot with row, tail and next')
                row = arg['row']
                slots[key] = arg
            ok = (isinstance(row, list) and len(row) == ty.size
                  and all(valid(x, ty.width) for x in row))
        if not ok:
            raise ValueError(f'invalid input for {key}: {ty}')
        env[key] = arg

    def expr(n):
        op, a = n.op, n.args
        if op == 'lit':
            return a[0]
        if op == 'name':
            return env[n.t.s]
        if op == 'bits':
            return (expr(a[0]) >> a[1]) & ((1 << a[2]) - 1)
        if op == 'field':
            base, _, field = a
            return (expr(base) >> field.start) & field.mask
        if op == 'pack':
            result = 0
            for field, rhs in a[1]:
                part = expr(rhs)
                if not 0 <= part <= field.mask:
                    raise AssertionError('unchecked wire field overflow')
                result |= part << field.start
            return result
        if op == 'index':
            i = expr(a[0])
            events.append(['read', n.t.s, i])
            return env[n.t.s][i]
        if op == 'acquire':
            events.append(['acquire', a[0].s])
            return env[a[0].s]
        x, y = expr(a[0]), expr(a[1])
        if op in ('>>', '<<') and y >= module.widths[id(a[0])]:
            raise AssertionError('illegal shift reached')
        r = OPS[op.rstrip('%')](x, y)
        if op.endswith('%') or op == '<<':
            r &= (1 << module.widths[id(n)]) - 1
        if type(r) is int and not valid(r, module.widths[id(n)]):
            raise AssertionError('unchecked mathematical overflow')
        return r

    def block(body):
        for st in body:
            op, a = st.op, st.args
            if op == 'let':
                env[a[0].s] = expr(a[1])
            elif op == 'checked':
                v = CHECK[st.t.s](expr(a[1]), expr(a[2]))
                if not valid(v, module.widths[id(a[1])]):
                    return block(a[3])
                env[a[0].s] = v
            elif op == 'guard':
                if not expr(a[0]):
                    return block(a[1])
            elif op == 'if':
                outer = env.copy()
                result = block(a[1] if expr(a[0]) else a[2])
                if result is not None:
                    return result
                # Scalars declared in an arm expire, but staged values survive.
                env.clear()
                env.update(outer)
            elif op == 'stage':
                fields[a[1]] = expr(a[2])
            elif op == 'return':
                return expr(a[0])
            else:
                key = a[0].s
                r = expr(a[1])
                slot = slots[key]
                if op == 'publish':
                    for i in range(len(slot['row'])):
                        slot['row'][i] = fields[i]
                        events.append(['write', key, i])
                    slot['tail'] = slot['next']
                    events.append(['release', key, slot['next']])
                elif op == 'cancel':
                    events.append(['cancel', key])
                else:
                    raise AssertionError(op)
                return r
        return None

    result = block(p.body)
    if result is None:
        raise AssertionError('unterminated procedure')
    return dict(result=result, slots=slots, events=events)
