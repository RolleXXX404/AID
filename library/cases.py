"""Deterministic AID input shapes and bounded, type-preserving simplification.

Floating inputs are always encoded as exact words. All aggregate constructors
create independent writable objects. There is no execution or file I/O here.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations
from random import Random

import floatmath as fp
import signedmath as signed
from workspaces import bundle_args


def require(ok, why):
    if not ok:
        raise ValueError(why)


@dataclass(frozen=True)
class Word:
    lo: int
    hi: int
    precision: int = 0
    variants: tuple[tuple[str, int], ...] = ()
    boolean: bool = False

    def accepts(self, n):
        if self.boolean:
            return type(n) is bool
        return type(n) is int and self.lo <= n <= self.hi and (not self.variants or n in self.codes)

    @cached_property
    def codes(self):
        return tuple(v for _, v in self.variants)

    @cached_property
    def edges(self):
        if self.boolean:
            return False, True
        if self.precision:
            w = self.precision
            sign = 1 << (w - 1)
            inf = fp.infinity(w)
            one = fp.pack(1, w)
            return (
                0,
                sign,
                one,
                one | sign,
                inf,
                inf | sign,
                fp.nan(w),
                1,
                sign | 1,
                inf - 1,
                inf + 1,
                sign | inf | 1,
            )
        if self.variants:
            return tuple(sorted(self.codes))
        near = min(self.hi, max(self.lo, 0))
        anchors = (
            near,
            self.hi,
            self.lo,
            1,
            -1,
            2,
            -2,
            self.hi - 1,
            self.lo + 1,
            3,
            4,
            7,
            8,
            15,
            16,
            31,
            32,
            63,
            64,
            127,
            128,
            255,
            256,
            511,
            512,
            1023,
            1024,
            2**31,
            2**32 - 1,
            2**32,
            2**63,
        )
        return tuple(dict.fromkeys(n for n in anchors if self.accepts(n)))

    def encode(self, n):
        return f'0x{n:0{self.precision // 4}x}' if self.precision else n

    def normalize(self, value):
        if self.precision:
            return self.encode(fp.pack(value, self.precision))
        if self.variants and isinstance(value, str):
            value = dict(self.variants).get(value)
        require(self.accepts(value), 'input is outside its type or requested range')
        return value

    def draw(self, case, rng):
        if self.boolean:
            return bool(max(case, 0)) if case < 2 else bool(rng.getrandbits(1))
        if case < 0:
            return self.encode(self.edges[0])
        if case < 3 or (self.precision and case < len(self.edges)):
            pick = self.edges[case % len(self.edges)]
        elif case < 8 or rng.randrange(2):
            pick = rng.choice(self.edges)
        elif self.variants:
            pick = rng.choice(self.codes)
        else:
            pick = rng.randint(self.lo, self.hi)
        return self.encode(pick)

    def smaller(self, value):
        if self.boolean:
            if value:
                yield False
            return
        if self.precision:
            n = int(value, 16)
            for x in self.edges:
                if x == n:
                    return
                yield self.encode(x)
            # Clear payload or mantissa bits only when the word decreases.
            for bit in reversed(range(self.precision)):
                v = n & ~(1 << bit)
                if v < n and v not in self.edges:
                    yield self.encode(v)
            return
        if self.variants:
            for n in self.edges:
                if n == value:
                    return
                yield n
            return
        base = self.edges[0]
        if value == base:
            return
        distance = abs(value - base)
        direction = 1 if value > base else -1
        moves = [0, *range(1, min(9, distance))]
        for i in reversed(range(distance.bit_length())):
            moves.extend((distance >> i, distance - (1 << i)))
        for delta in dict.fromkeys(moves):
            if 0 <= delta < distance:
                yield base + direction * delta


U32 = Word(0, 2**32 - 1)


@dataclass(frozen=True)
class Array:
    length: int
    item: object


@dataclass(frozen=True)
class History:
    capacity: int
    word: Word


@dataclass(frozen=True)
class Endpoint:
    row: object
    cursor: str


def word(ty, bounds=None):
    if ty.width == 1:
        require(bounds is None, 'integer ranges do not apply to bool')
        return Word(0, 1, boolean=True)
    domain = ty.domain
    lo, hi = 0, (1 << ty.width) - 1
    variants = ()
    if fp.real(domain):
        require(bounds is None, 'integer range required')
        return Word(lo, hi, precision=ty.width)
    if domain and (signed.signed(domain) or domain.value_class):
        lo, hi = domain.low, domain.high
    elif domain and not domain.address:
        variants = tuple((domain.label(n), n) for _, n in domain.variants)
        require(variants, 'empty nominal domain')
    if bounds is not None:
        start, stop = bounds
        require(
            type(start) is int and type(stop) is int and lo <= start < stop <= hi + 1,
            'invalid half-open range',
        )
        lo, hi = start, stop - 1
        if variants:
            variants = tuple((k, v) for k, v in variants if lo <= v <= hi)
            require(variants, 'range contains no declared variant')
    return Word(lo, hi, variants=variants)


def shape(proc, reads, ranges):
    fields = []
    rest = dict(ranges)
    for token, ty in proc.params:
        if ty.kind == 'int':
            fields.append(word(ty, rest.pop(token.s, None)))
        elif ty.kind == 'signal':
            fields.append(History(reads.get(token.s, 0), word(ty, rest.pop(token.s, None))))
        else:
            require(ty.kind in ('slot', 'receipt', 'view'), 'unsupported argument type')
            if ty.record:
                row = {
                    m.name.s: word(m, rest.pop(token.s + '.' + m.name.s, None)) for m in ty.record.fields
                }
                if ty.block:
                    row = Array(ty.size, row)
            else:
                row = Array(ty.size, word(ty, rest.pop(token.s, None)))
            if ty.kind != 'view':
                row = Endpoint(row, 'tail' if ty.kind == 'slot' else 'head')
            fields.append(row)
    require(not rest, '--range must name an integer parameter, signal, array or field')
    return tuple(bundle_args(proc, fields) if proc.workspaces else fields)


def words(spec):
    """Count before allocating large buffers."""
    if isinstance(spec, Word):
        return 1
    if isinstance(spec, Array):
        return spec.length * words(spec.item)
    if isinstance(spec, History):
        return spec.capacity
    if isinstance(spec, Endpoint):
        return 2 + words(spec.row)
    return sum(words(part) for part in (spec.values() if isinstance(spec, dict) else spec))


def draw(spec, case, rng):
    if isinstance(spec, Word):
        return spec.draw(case, rng)
    if isinstance(spec, Array):
        return [draw(spec.item, case, rng) for _ in range(spec.length)]
    if isinstance(spec, History):
        return {'reads': [spec.word.draw(case, rng) for _ in range(spec.capacity)]}
    if isinstance(spec, Endpoint):
        pos = U32.draw(case, rng)
        return {'row': draw(spec.row, case, rng), spec.cursor: pos, 'next': (pos + 1) % (2**32)}
    if isinstance(spec, dict):
        return {k: draw(v, case, rng) for k, v in spec.items()}
    return [draw(v, case, rng) for v in spec]


def samples(spec, seed, count):
    require(type(seed) is int and 0 <= seed < 2**64, 'expected a u64 seed')
    require(type(count) is int and count > 0, 'expected a positive case count')
    rng = Random(seed)
    for i in range(count):
        yield draw(spec, i, rng)


def normalize(spec, value):
    if isinstance(spec, Word):
        return spec.normalize(value)
    if isinstance(spec, Array):
        require(type(value) is list and len(value) == spec.length, 'wrong array extent')
        return [normalize(spec.item, v) for v in value]
    if isinstance(spec, History):
        if type(value) is int:
            return {'reads': [spec.word.normalize(value)] * spec.capacity}
        require(
            type(value) is dict and value.keys() == {'reads'} and type(value['reads']) is list,
            'expected a signal word or a reads array',
        )
        return {'reads': [spec.word.normalize(v) for v in value['reads']]}
    if isinstance(spec, Endpoint):
        return normalize({'row': spec.row, spec.cursor: U32, 'next': U32}, value)
    if isinstance(spec, dict):
        require(type(value) is dict and value.keys() == spec.keys(), 'record fields do not match')
        return {k: normalize(t, value[k]) for k, t in spec.items()}
    require(type(value) is list and len(spec) == len(value), 'wrong argument count')
    return [normalize(t, v) for t, v in zip(spec, value, strict=True)]


def _spans(n):
    size = n
    while size:
        for i in range(0, n, size):
            yield i, min(n, i + size)
        if size == 1:
            return
        size = (size + 1) // 2


def reductions(spec, value):
    """Every candidate drops observations or decreases at least one word.

    Each trial is represented by a fresh path through the input. The test
    callback must leave shared subtrees read-only, as the AID interpreter does.
    """
    if isinstance(spec, Word):
        yield from spec.smaller(value)
        return
    if isinstance(spec, History):
        readings = value['reads']
        for lo, hi in _spans(len(readings)):
            yield {'reads': readings[:lo] + readings[hi:]}
        for candidate in reductions(Array(len(readings), spec.word), readings):
            yield {'reads': candidate}
        return
    if isinstance(spec, Endpoint):
        for row in reductions(spec.row, value['row']):
            yield {**value, 'row': row}
        name = spec.cursor
        paired = value['next'] == (value[name] + 1) % (2**32)
        for pos in U32.smaller(value[name]):
            other = (pos + 1) % (2**32) if paired else value['next']
            yield {**value, name: pos, 'next': other}
        if not paired:
            for end in U32.smaller(value['next']):
                yield {**value, 'next': end}
        return
    if isinstance(spec, Array):
        item = spec.item
        neutral = draw(item, -1, None)
        for start, end in _spans(len(value)):
            if end - start > 1 and any(value[i] != neutral for i in range(start, end)):
                yield value[:start] + [draw(item, -1, None) for _ in range(end - start)] + value[end:]
        pairs = ((i, item) for i in range(len(value)) if value[i] != neutral)
    else:
        pairs = spec.items() if isinstance(spec, dict) else enumerate(spec)
    for key, part in pairs:
        for candidate in reductions(part, value[key]):
            data = value.copy()
            data[key] = candidate
            yield data
    if isinstance(spec, Array):
        return
    # A two-word relation may prevent either operand from decreasing on
    # its own. Try translations and swaps only in identical domains.
    # Keep a strict lexicographic descent in distance from the neutral
    # words. The check callback, not these proposals, decides equivalence
    # of the failure signatures.
    parts = spec.items() if isinstance(spec, dict) else enumerate(spec)
    fields = [
        (k, w) for k, w in parts
        if isinstance(w, Word) and not w.boolean and not w.precision and not w.variants
    ]
    for (i, word_a), (j, word_b) in combinations(fields, 2):
        if word_a != word_b:
            continue
        base = word_a.edges[0]
        x, y = value[i] - base, value[j] - base
        if x * y > 0:
            shift = min(abs(x), abs(y)) * (1 if x > 0 else -1)
            moved = value.copy()
            moved[i] -= shift
            moved[j] -= shift
            yield moved
        if abs(x) > abs(y):
            moved = value.copy()
            moved[i], moved[j] = value[j], value[i]
            yield moved


def shrink(spec, original, preserves, budget):
    """A greedy local search. Count rejected and accepted experiments alike."""
    require(type(budget) is int and budget >= 0, 'expected nonnegative shrink budget')
    best = normalize(spec, original)
    if not budget:
        return best, dict(status='skipped', attempts=0, accepted=0)
    attempts = accepted = 0
    while True:
        for candidate in reductions(spec, best):
            if attempts >= budget:
                return best, dict(
                    status='unknown', cutoff='shrink_budget', attempts=attempts, accepted=accepted
                )
            attempts += 1
            keep = preserves(candidate)
            require(type(keep) is bool, 'the shrink predicate must be boolean')
            if keep:
                best = candidate
                accepted += 1
                break
        else:
            return best, dict(status='local', attempts=attempts, accepted=accepted)
