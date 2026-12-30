"""Finite proof-only data flow between calls made by an external adapter.

The checker establishes byte identity and access rights between named call
sites. The caller of this API must separately prove the mathematical link
between the producer's postconditions and the consumer's requirement.
"""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256

from mutation_model import Inconclusive


class Rejected(ValueError):
    """The proposed schedule is inconsistent with its required links."""


def require(test, message):
    if not test:
        raise Rejected(message)


@dataclass(frozen=True)
class Area:
    name: str
    words: int
    width: int = 32
    writable: bool = True


@dataclass(frozen=True)
class At:
    area: str
    start: int = 0
    via: str | None = None  # active lease or new owner after a move


@dataclass(frozen=True)
class Port:
    name: str
    mode: str
    words: int
    width: int


@dataclass(frozen=True)
class Stage:
    symbol: str
    target: str
    digest: str
    ports: tuple[Port, ...]
    accepted: int

    @classmethod
    def bind(cls, source, module, name, accepted=0):
        """Use exactly the checked bytes, target, declarations and export."""
        data = source.encode('utf-8')
        unit = module.for_build(data)
        key = unit.resolve(name)
        require(key in unit.exports, 'handoff requires an exported procedure')
        p = unit.exports[key]
        if p.returns or type(accepted) is not int or not 0 <= accepted < 1 << p.result:
            raise Inconclusive('handoff needs a plain unsigned status')
        ports = []
        for token, ty in p.params:
            if (
                ty.domain
                or ty.record
                or not (ty.kind == 'int' or ty.kind == 'view' and ty.mode in ('loan', 'edit'))
            ):
                raise Inconclusive('handoff supports unsigned scalars and explicit loan/edit word arrays')
            mode = 'value' if ty.kind == 'int' else ty.mode
            ports.append(Port(token.s, mode, ty.size, ty.width))
        return cls(key, unit.target, sha256(data).hexdigest(), tuple(ports), accepted)


@dataclass(frozen=True)
class Call:
    label: str
    stage: Stage
    args: tuple[At | int, ...]
    ok: str
    fail: str
    test: int = 0


@dataclass(frozen=True)
class Change:
    label: str
    op: str  # write, acquire, loan, edit, end, move, drop
    at: At
    next: str
    value: int | None = None  # word written or a supplied independent observation


@dataclass(frozen=True)
class Branch:
    label: str
    yes: str
    no: str
    constant: bool | None = None  # otherwise both edges are possible


@dataclass(frozen=True)
class Stop:
    label: str


@dataclass(frozen=True)
class Link:
    """The entire destination argument or terminal area must be this exact slice on every path."""

    source: str | None  # None means the original named input area
    output: str
    start: int
    destination: str
    argument: str


@dataclass(frozen=True)
class Gate:
    """Every path to the destination must observe success of the named call."""

    source: str
    destination: str


@dataclass(frozen=True)
class Fixed:
    destination: str
    argument: str
    value: int


@dataclass(frozen=True)
class Contract:
    """Independent expectations, kept unchanged when the adapter is mutated."""

    calls: tuple[tuple[str, Stage], ...]
    links: tuple[Link, ...] = ()
    gates: tuple[Gate, ...] = ()
    fixed: tuple[Fixed, ...] = ()


@dataclass(frozen=True)
class Schedule:
    areas: tuple[Area, ...]
    steps: tuple[Call | Change | Branch | Stop, ...]


def verify(plan, contract):
    from .forward import track
    from .reverse import audit

    report = track(plan, contract)
    audit(plan, contract)
    return report
