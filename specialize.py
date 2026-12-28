"""Checked partial application of one unsigned scalar argument.

The output remains normal AID, with a different symbol and a shorter ABI.
Parse and check it again. The original source must pass independently.
"""
from __future__ import annotations

from check import compile_source
from syntax import AidError, IDENT, Node, Token, lex, number


def binding(text):
    name, sep, literal = text.partition('=')
    try:
        tokens = list(lex(literal))
        if sep and IDENT.fullmatch(name) and len(tokens) == 2 and literal == tokens[0].s:
            return name, number(tokens[0])
    except AidError:
        pass
    raise ValueError('expected NAME=UNSIGNED_LITERAL')


def _declaration(name, ty):
    if ty.record or ty.domain or ty.mode:
        return f'{name.s}: {ty.text()}'
    scalar = f'u{ty.width}'
    if ty.kind == 'int':
        return f'{name.s}: {scalar}'
    count = '' if ty.kind == 'signal' else f', {ty.size}'
    return f'{name.s}: {ty.kind}<{scalar}{count}>'


def _shape(item):
    """Compare parsed trees ignoring source positions, never token spelling."""
    if isinstance(item, Token):
        return item.s
    if isinstance(item, Node):
        return item.t.s, item.op, _shape(item.args)
    if isinstance(item, (list, tuple)):
        return tuple(_shape(value) for value in item)
    return item


def _verify(original, clone, parameter, value, alias=None):
    remaining = [(n, ty) for n, ty in original.params if n.s != parameter]
    _, ty = next(pair for pair in original.params if pair[0].s == parameter)
    first, *body = clone.body
    if (ty.kind != 'int' or _shape(clone.params) != _shape(remaining)
            or clone.result != original.result or clone.returns != original.returns
            or _shape(clone.effects) != _shape(original.effects)
            or _shape(clone.order) != _shape(original.order)
            or _shape(body) != _shape(original.body) or first.op != 'let'):
        raise ValueError('specialization changed the ABI, effects or body')
    name, rhs, width = first.args
    if name.s != parameter or width != ty.width or rhs.op != 'lit' or rhs.args != (value,):
        raise ValueError('specialization changed the scalar binding')
    if original.ensures or clone.ensures:
        from postcheck import render_clause
        expected = [render_clause(c, original, {parameter: alias}) for c in original.ensures]
        if [render_clause(c, clone) for c in clone.ensures] != expected:
            raise ValueError('specialization changed the postconditions')


def specialize(source, parameter, value, *, proc=None, target='aarch64'):
    """Emit one copy for every selected procedure declaring this parameter."""
    source = source.replace('\r\n', '\n').replace('\r', '\n')
    module = compile_source(source, target)
    if module.package:
        # A standalone specialization uses the already resolved, collision-free
        # identifiers. Resolve before selecting any procedure to enforce privacy.
        return specialize(module.package.flatten(),parameter,value,proc=module.resolve(proc),target=target)
    if proc is not None and proc not in module.exports:
        raise ValueError(f'no procedure {proc!r}')
    if not isinstance(parameter, str) or not IDENT.fullmatch(parameter) or type(value) is not int:
        raise ValueError('expected an integer binding and a parameter name')

    # Only use delimiters produced by the lexer. Comments can contain arbitrary
    # braces and the word "proc". Newlines in the wire prefix stay in place.
    lines = [0] + [i + 1 for i, c in enumerate(source) if c == '\n']
    tokens = list(lex(source))
    offsets = {(t.line,t.col):i for i,t in enumerate(tokens)}
    starts = [offsets[p.name.line,p.name.col]-1 for p in module.procs.values()] + [len(tokens)-1]

    def position(token):
        return lines[token.line-1] + token.col-1

    pieces = []
    if module.wires or module.constants or module.domains or module.records:
        pieces.append(source[:position(tokens[starts[0]-1])+1] + '\n')
    prefix_len = len(pieces)
    helpers = []
    selected, aliases = {}, {}
    used = {tok.s for tok in tokens}
    for original, start, end in zip(module.procs.values(), starts[:-1], starts[1:], strict=True):
        if original.internal:
            helpers.append(source[position(tokens[start]):position(tokens[end-1])+1]+'\n')
            continue
        if proc is not None and original.name.s != proc:
            continue
        types = {name.s: ty for name, ty in original.params}
        if parameter not in types:
            continue
        ty = types[parameter]
        if ty.kind != 'int':
            raise ValueError(f'{original.name.s}.{parameter} is a resource, expected a scalar')
        if ty.domain:
            raise ValueError(f'{original.name.s}.{parameter} is a nominal code, expected an integer')
        if not 0 <= value < 1 << ty.width:
            raise ValueError(f'{value} does not fit u{ty.width}')
        symbol = f'{original.name.s}__{parameter}_{value}'
        if any(symbol in table for table in (module.procs, module.wires, module.constants,
                                             module.records, module.domains)):
            raise ValueError(f'specialized name already exists: {symbol}')
        params = ', '.join(_declaration(n, t) for n, t in original.params if n.s != parameter)
        close = next(t for t in tokens[start:end] if t.s == ')')
        brace = next(t for t in tokens[start:end] if t.s == '{')
        output = source[position(close):position(brace)+1]
        alias = None
        if original.ensures:
            # Body locals have no scope in a contract. Preserve the width of
            # the removed argument, including in otherwise untyped expressions.
            from postcheck import render_clause
            if ty.width not in aliases:
                alias = f'AID_BOUND_{parameter}_{ty.width}'
                while alias in used:
                    alias += '_'
                aliases[ty.width] = alias
                used.add(alias)
            alias = aliases[ty.width]
            start_post = next(tokens[i] for i in range(start+1, end)
                              if tokens[i].s == 'ensures' and tokens[i-1].s == ']')
            clauses = [render_clause(c, original, {parameter: alias}) for c in original.ensures]
            output = (source[position(close):position(start_post)]
                      + 'ensures [' + ', '.join(clauses) + '] {')
        selected[symbol] = original, alias
        body = source[position(brace)+1:position(tokens[end-1])+1]
        pieces.append(f'proc {symbol}({params}{output}\n    let {parameter}: u{ty.width} = {value};{body}\n')
    if not selected:
        raise ValueError(f'no matching parameter {parameter!r}')

    pieces[prefix_len:prefix_len] = [f'const {alias}: u{width} = {value};'
                                      for width, alias in aliases.items()] + helpers
    result = '\n'.join(pieces)
    try:
        checked = compile_source(result, target)
    except AidError as ex:
        # Generated locations are not source locations in the original file.
        raise ValueError(f'specialization rejected during recheck: {ex}') from ex
    if (checked.exports.keys() != selected.keys() or checked.wires != module.wires
            or checked.domains != module.domains or checked.records != module.records
            or checked.constants.keys() != module.constants.keys() | set(aliases.values())
            or any(checked.constants[k] != c for k,c in module.constants.items())):
        raise ValueError('specialization changed the wire layout or procedure set')
    for width, alias in aliases.items():
        c = checked.constants[alias]
        if (c.width, c.value, c.domain) != (width, value, None):
            raise ValueError('specialization changed the postcondition binding')
    for symbol, (original, alias) in selected.items():
        _verify(original, checked.procs[symbol], parameter, value, alias)
    return result
