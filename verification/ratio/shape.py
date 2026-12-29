"""Bind the unsigned division lemmas to the actual verified SSA graph.

Accept precisely the checked limb operations and 64 instances of the digit
recurrence. Source names, whitespace and SSA numbering are immaterial.
"""

from flow import Branch, Compute, Finish, Jump, Ref, ScalarPhi, Store
from objectinfo import require
from postcheck import render_clause


def param(i):
    return Ref(f'p{i}', 64)


def ref(x):
    return Ref(x, 64) if type(x) is int else x


class Cursor:
    def __init__(self, blocks, label='entry'):
        self.blocks = blocks
        require(label in blocks, 'repeated or missing block')
        self.block = blocks.pop(label)
        self.pos = 0

    def instruction(self, kind):
        require(self.pos < len(self.block.instructions), 'missing instruction')
        inst = self.block.instructions[self.pos]
        require(isinstance(inst, kind), f'expected {kind.__name__}')
        self.pos += 1
        return inst

    def value(self, op, *args, callee=None):
        inst = self.instruction(Compute)
        require(
            inst.op == op and inst.resource == callee and inst.args == tuple(map(ref, args)),
            f'wrong operands or operation for {op}',
        )
        require(
            inst.result.width == (1 if op in ('>=', '<', '!=') else 64) and inst.result.domain is None,
            'unexpected word type',
        )
        return inst.result

    def bind(self, x):
        return self.value('bind', x)

    def end(self, kind):
        require(
            self.pos == len(self.block.instructions) and isinstance(self.block.end, kind),
            'unexpected operation or control flow',
        )
        return self.block.end

    def branch(self, predicate):
        arm = self.end(Branch)
        require(arm.condition == predicate, 'branch depends on the wrong condition')
        return Cursor(self.blocks, arm.yes), Cursor(self.blocks, arm.no)

    def join(self, other, yes, no):
        target = self.end(Jump).target
        require(other.end(Jump).target == target, 'different destination for the two arms')
        node = Cursor(self.blocks, target)
        phi = node.instruction(ScalarPhi)
        require(
            dict(phi.incoming) == {self.block.label: yes, other.block.label: no}, 'wrong digit at the join'
        )
        require(phi.result.width == 64 and phi.result.domain is None, 'unexpected digit type')
        return node, phi.result

    def returned(self, value):
        end = self.end(Finish)
        require(end.op == 'return' and end.result == value, 'unexpected return value')


def high(at):
    a, b = param(0), param(1)
    mask = 2**32 - 1
    al = at.bind(at.value('&', a, mask))
    ah = at.bind(at.value('>>', a, 32))
    bl = at.bind(at.value('&', b, mask))
    bh = at.bind(at.value('>>', b, 32))
    t = at.bind(at.value('+', at.value('*', ah, bl), at.value('>>', at.value('*', al, bl), 32)))
    u = at.bind(at.value('+', at.value('*', al, bh), at.value('&', t, mask)))
    top = at.value('+', at.value('*', ah, bh), at.value('>>', t, 32))
    at.returned(at.value('+', top, at.value('>>', u, 32)))


def division(at):
    rem, digits, divisor = at.bind(param(0)), at.bind(param(1)), param(2)
    for _ in range(64):
        partial = at.bind(at.value('|', at.value('<<', rem, 1), at.value('>>', digits, 63)))
        bit = at.bind(at.value('>>', rem, 63))
        yes, no = at.branch(at.value('>=', partial, divisor))
        at, take = yes.join(no, yes.bind(1), bit)
        rem = at.bind(at.value('-%', partial, at.value('*', divisor, take)))
        digits = at.bind(at.value('|', at.value('<<', digits, 1), take))
    at.returned(digits)


def wrapper(module, proc, at, fixed):
    status = proc.returns
    require(
        status and {k.s: v for k, v in status.variants} == {'Ok': 0, 'ZeroDivisor': 1, 'Overflow': 2},
        'changed status domain',
    )
    a = param(1)
    b, d = (10**9, param(2)) if fixed else (param(2), param(3))
    ok, zero = at.branch(at.value('!=', d, 0))
    zero.returned(Ref(1, 32, status))
    top = ok.bind(ok.value('call', a, b, callee=module.resolve('ratio::high')))
    fit, overflow = ok.branch(ok.value('<', top, d))
    overflow.returned(Ref(2, 32, status))
    low = fit.value('*%', a, b)
    result = fit.value('call', top, low, d, callee=module.resolve('ratio::quotient'))
    if not fixed:
        result = fit.bind(result)
    store = fit.instruction(Store)
    require(
        (store.resource, store.index, store.value) == (proc.params[0][0].s, 0, result),
        'wrong output cell or value',
    )
    fit.returned(Ref(0, 32, status))


def verify(module, *, ticks=True):
    names = ['ratio::high', 'ratio::quotient', 'ratio::muldiv']
    if ticks:
        names.append('nanoseconds')
    for key in names:
        name = module.resolve(key)
        proc = module.procs[name]
        graph = module.graphs[name]
        blocks = {b.label: b for b in graph.blocks}
        require(len(blocks) == len(graph.blocks), 'duplicate block')
        at = Cursor(blocks)
        shape = [ty.text() for _, ty in proc.params]
        if key in names[:2]:
            require(proc.internal and proc.result == 64 and proc.returns is None, 'wrong helper ABI')
            require(shape == ['u64'] * (2 if key == names[0] else 3), 'wrong helper parameters')
            if key == names[0]:
                require(not proc.requires, 'high must be total')
                high(at)
            else:
                args = [n.s for n, _ in proc.params]
                require(
                    [render_clause(x, proc) for x in proc.requires] == [f'({args[0]} < {args[2]})'],
                    'wrong quotient domain',
                )
                division(at)
        else:
            fixed = key == 'nanoseconds'
            require(not proc.internal and proc.result == 32, 'wrong status ABI')
            require(shape == ['edit view<u64,1>'] + ['u64'] * (2 if fixed else 3), 'wrong operand layout')
            wrapper(module, proc, at, fixed)
        require(not blocks, 'unaccounted control flow')
