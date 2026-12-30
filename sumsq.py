"""Opt-in structural proof for a left fold of separately rounded squares.

The checker consumes the verified, unfused counted region. It recognizes
one recurrence only. Failure means the requested certificate is absent.
No input range, equality or arithmetic fact is assumed by the SMT checker.
"""

import floatmath as fp
from flow import Branch, Compute, Finish, Jump, Ref, Step, Walk
from syntax import AidError


def certify(proc, graph):
    """Prove the induction base, the exact transition and the unique exit."""

    def require(ok, reason):
        if not ok:
            proc.name.fail('E73', f'{proc.name.s}: ordered sum of squares requires {reason}')

    def real(ref, width):
        return isinstance(ref, Ref) and ref.width == width and fp.real(ref.domain)

    def operation(item, op, args):
        return isinstance(item, Compute) and item.op == op and item.args == args

    require(proc.fp and fp.real(proc.returns) and len(proc.params) == 1, 'one floating input and result')
    ((param, ty),) = proc.params
    width = proc.result
    require(
        ty.buffer
        and ty.mode == 'loan'
        and ty.record is None
        and fp.real(ty.domain)
        and ty.width <= width
        and not proc.workspaces,
        'a single loan buffer with no narrowing',
    )
    require(len(graph.blocks) == 4, 'one counted loop and no early exit')
    entry, header, body, exit_block = graph.blocks
    require(
        entry.label == 'entry'
        and type(entry.end) is Jump
        and entry.end.target == header.label
        and len(entry.instructions) == 1,
        'one initial accumulator',
    )
    (init,) = entry.instructions
    require(
        isinstance(init, Compute)
        and init.op == 'bind'
        and len(init.args) == 1
        and real(init.result, width)
        and real(init.args[0], width)
        and init.args[0].key == 0,
        'positive zero at the result precision',
    )
    require(len(header.instructions) == 2, 'one pre-tested loop')
    loop, test = header.instructions
    require(
        isinstance(loop, Walk)
        and loop.invariants
        and loop.predecessor == entry.label
        and loop.maximum == ty.size
        and loop.count == Ref(ty.size, 32)
        and len(loop.carried) == 1,
        'a fixed trip count equal to the full input length',
    )
    _, base, total = loop.carried[0]
    require(base == init.result and real(total, width), 'the initialized accumulator on the backedge')
    require(
        operation(test, '<', (loop.result, loop.count))
        and isinstance(header.end, Branch)
        and header.end.condition == test.result
        and header.end.yes == body.label
        and header.end.no == exit_block.label,
        'the consecutive indices 0 through length minus one',
    )
    require(
        isinstance(body.end, Step) and body.end.header == header.label and len(body.end.updated) == 1,
        'one returning backedge',
    )
    # The input may be read twice, or bound once to a scalar (possibly
    # widened). The immutable loan has one value at this index on both reads.
    code = body.instructions
    require(len(code) in (5, 6), 'a single square and a single addition')
    sources = code[:-3]
    product, addition, update = code[-3:]
    first = sources[0]
    require(
        operation(first, 'index', (loop.result,))
        and first.resource == param.s
        and real(first.result, ty.width),
        'a read at the current loop index',
    )
    if len(sources) == 2 and isinstance(sources[1], Compute) and sources[1].op == 'index':
        second = sources[1]
        require(
            operation(second, 'index', (loop.result,))
            and second.resource == param.s
            and real(second.result, width)
            and width == ty.width,
            'the same current element for both factors',
        )
        factors = (first.result, second.result)
    else:
        value = first.result
        if len(sources) == 3:
            cast = sources[1]
            require(
                operation(cast, 'to_float', (value,)) and real(cast.result, width),
                'an exact conversion before multiplication',
            )
            value = cast.result
        saved = sources[-1]
        require(
            operation(saved, 'bind', (value,)) and real(value, width) and real(saved.result, width),
            'one local binding of the current element',
        )
        factors = (saved.result, saved.result)
    require(
        operation(product, '*', factors) and real(product.result, width),
        'a separately rounded square at the result precision',
    )
    require(
        operation(addition, '+', (total, product.result))
        and real(addition.result, width)
        and operation(update, 'bind', (addition.result,))
        and body.end.updated == (update.result,),
        'the previous accumulator plus exactly that square',
    )
    require(
        not exit_block.instructions
        and isinstance(exit_block.end, Finish)
        and exit_block.end.op == 'return'
        and exit_block.end.result == total,
        'the final accumulator as the only result',
    )
    return dict(
        input=param.s,
        elements=ty.size,
        element=f'f{ty.width}',
        accumulator=f'f{width}',
        initial='+0',
        order='ascending',
        operations=['mul.rne', 'add.rne'],
    )


def require_sumsq(module, names):
    if not isinstance(names, (tuple, list)) or not all(isinstance(k, str) and k for k in names):
        raise ValueError('expected a sequence of function names for --require-sumsq')
    result = {}
    for name in names:
        key = module.resolve(name)
        if key not in module.procs or module.source_name(key) != name or name in result:
            next(iter(module.procs.values())).name.fail('E73', f'expected one function named {name}')
        proc = module.procs[key]
        try:
            result[name] = certify(proc, module.graphs[key])
        except AidError as exc:
            if module.package:
                module.package.explain(exc)
            raise
    return result
