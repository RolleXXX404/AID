"""Read-only admission predicates for generated cases and each reduction trial."""

from __future__ import annotations

from dataclasses import dataclass, replace
import re

from library.cases import require
from model import run
from tool_reports import public_procedure
from workspaces import Binding


@dataclass(frozen=True)
class Argument:
    """One external argument or one projected buffer in a workspace."""

    index: int
    member: str | None = None

    def get(self, data):
        value = data[self.index]
        return value if self.member is None else value[self.member]


def parameters(proc):
    """Expose the actual ABI arguments, including grouped arguments only once."""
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


def compatible(actual, formal):
    if isinstance(actual, Binding) or isinstance(formal, Binding):
        return (
            isinstance(actual, Binding)
            and isinstance(formal, Binding)
            and formal.mode == 'loan'
            and actual.layout == formal.layout
        )
    if formal.kind == 'int':
        return actual == formal
    if formal.kind != 'view' or formal.writable or actual.kind != 'view':
        return False
    # The predicate borrows the initial value for this separate invocation.
    # No signal, endpoint, cursor or writable parameter is converted to a view.
    return replace(actual, mode=formal.mode) == formal


@dataclass(frozen=True)
class Check:
    name: str
    arguments: tuple[Argument, ...]
    labels: tuple[str, ...]

    def evaluate(self, module, data):
        return run(module, self.name, [a.get(data) for a in self.arguments])['result']


def bind(module, proc, where):
    require(type(where) in (list, tuple), 'expected a list of input predicates')
    if not where:
        return ()
    actual = {}
    for i, (name, ty) in enumerate(parameters(proc)):
        actual[name] = (Argument(i), ty)
        if isinstance(ty, Binding):
            for key, projected in ty.projects():
                actual[key] = (Argument(i, key.split('.', 1)[1]), projected)
    checks = []
    for item in where:
        require(type(item) is str, 'expected --where NAME or NAME(arg,...)')
        call = re.fullmatch(r'([A-Za-z_][A-Za-z_0-9]*(?:::[A-Za-z_][A-Za-z_0-9]*)*)(?:\(([^()]*)\))?', item)
        require(call is not None, 'expected --where NAME or NAME(arg,...)')
        name, arguments = call.groups()
        predicate = public_procedure(module, name)
        require(predicate.result in (1, 32) and predicate.returns is None, f'{name} must return bool or u32')
        formal = tuple(parameters(predicate))
        if arguments is None:
            labels = tuple(k for k, _ in formal)
        else:
            labels = tuple(x.strip() for x in arguments.split(',')) if arguments.strip() else ()
        require(len(labels) == len(formal), f'wrong number of input arguments for {name}')
        refs = []
        for label, (_, t) in zip(labels, formal, strict=True):
            require(label in actual, f'unknown input {label!r} in --where {name}')
            ref, supplied = actual[label]
            require(compatible(supplied, t), f'{name}: expected a matching scalar or loan for {label!r}')
            refs.append(ref)
        check = Check(name, tuple(refs), labels)
        require(check not in checks, f'duplicate input predicate {item}')
        checks.append(check)
    return tuple(checks)


class Admission:
    """An empty conjunction accepts all inputs. Rejections never count as comparisons."""

    def __init__(self, module, proc, where):
        self.module = module
        self.checks = bind(module, proc, where)
        self.rows = [
            dict(procedure=c.name, arguments=list(c.labels), rejected=0, rejected_shrinks=0)
            for c in self.checks
        ]

    def accepts(self, data, *, reduction=False, explicit=False):
        for check, row in zip(self.checks, self.rows, strict=True):
            status = check.evaluate(self.module, data)
            rejected = not status if type(status) is bool else status != 0
            if rejected:
                require(not explicit, f'explicit input rejected by {check.name}={str(status).lower()}')
                row['rejected_shrinks' if reduction else 'rejected'] += 1
                return False
        return True
