"""Small QF_BV lemmas for LLVM arithmetic flags.

A fact bounds a word provided that its listed input bounds hold. Every
nontrivial transfer is a separate universal check over fresh operands.
For a flagged operation the CFG must establish all input bounds at that
instruction. No path fact is added as a solver assumption.
"""

from dataclasses import dataclass
import re

from .proof import bv, equal, implies, joint
from .source import limit


@dataclass(frozen=True)
class Fact:
    low: int
    high: int
    sources: frozenset = frozenset()

    def contains(self, word, w):
        return joint(f'(bvule {bv(self.low, w)} {word})', f'(bvule {word} {bv(self.high, w)})')


class Ranges:
    def __init__(self, q):
        self.q = q
        self.facts = {}
        self.lemmas = set()
        self.required = set()
        self.operands = {}
        for (name, _), word in q.inputs.items():
            if name in q.spec.law.bounds:
                low, high = q.spec.law.bounds[name]
                if (low, high) != (0, limit(q.spec.law.views[name].width)):
                    self.facts[word] = Fact(low, high, frozenset([word]))

    def fact(self, name, w):
        if match := re.fullmatch(r'\(_ bv(\d+) \d+\)', name):
            value = int(match[1])
            return Fact(value, value)
        return self.facts.get(name, Fact(0, limit(w)))

    def operand(self, side, w, fact):
        # A local variable spans every value in this interval. Prove that
        # clearing unused high bits is lossless before using that projection.
        name = f'arg{side}_{w}'
        if name not in self.q.names:
            self.q.lines.append(f'(declare-const {name} (_ BitVec {w}))')
            self.q.names[name] = f'lemma operand {side}, u{w}'
        key = (name, fact.low, fact.high)
        if key not in self.operands:
            bits = fact.high.bit_length()
            if fact.low == fact.high:
                short = bv(fact.low, w)
            elif bits < w:
                short = self.q.define(w, f'((_ zero_extend {w - bits}) ((_ extract {bits - 1} 0) {name}))')
            else:
                short = name
            if short != name:
                self.q.obligation(
                    f'lossless interval {name} {fact.low}..{fact.high}',
                    implies(fact.contains(name, w), equal(name, short)),
                )
            self.operands[key] = short
        return self.operands[key]

    def transfer(self, on, op, flags, w, a, b, result):
        left, right = self.fact(a, w), self.fact(b, w)
        deps = left.sources | right.sources
        if flags:
            for word in sorted(deps):
                if (on, word) not in self.required:
                    self.required.add((on, word))
                    self.q.safety.append(implies(on, self.facts[word].contains(word, w)))
        if op in ('shl', 'lshr'):
            if not re.fullmatch(rf'\(_ bv\d+ {w}\)', b) or right.high >= w:
                return
            shift = right.high
            if op == 'shl':
                lo, hi = left.low << shift, left.high << shift
            else:
                lo, hi = left.low >> shift, left.high >> shift
        elif op == 'mul':
            lo, hi = left.low * right.low, left.high * right.high
        elif op == 'add':
            lo, hi = left.low + right.low, left.high + right.high
        elif op == 'sub':
            lo, hi = left.low - right.high, left.high - right.low
        else:
            raise ValueError(f'no interval transfer for {op}')
        # Unflagged machine arithmetic is modular. Crossing the unsigned
        # boundary gives a non-contiguous set, conservatively widened here.
        modulus = 1 << w
        if lo // modulus != hi // modulus:
            lo, hi = 0, modulus - 1
        bounds = Fact(lo % modulus, hi % modulus, deps)
        if (bounds.low, bounds.high) != (0, limit(w)):
            self.facts[result] = bounds
        elif not flags:
            return

        key = (op, tuple(flags), w, left.low, left.high, right.low, right.high)
        if key in self.lemmas:
            return
        self.lemmas.add(key)
        x = self.operand('a', w, left)
        y = self.operand('b', w, right)
        value = self.q.define(w, f'(bv{op} {x} {y})')
        tests = [bounds.contains(value, w)]
        for flag in flags:
            extension = 'sign_extend' if flag == 'nsw' else 'zero_extend'

            def wide(v):
                return f'((_ {extension} {w}) {v})'

            tests.append(equal(wide(value), f'(bv{op} {wide(x)} {wide(y)})'))
        domain = joint(left.contains(x, w), right.contains(y, w))
        self.q.obligation(
            f'transfer {op} u{w} {" ".join(flags)} [{left.low},{left.high}] [{right.low},{right.high}]',
            implies(domain, joint(*tests)),
        )
