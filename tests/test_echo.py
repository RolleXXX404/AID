"""Echo's AID interpreter against scalar arithmetic and protocol oracles."""
from itertools import product
from pathlib import Path
from random import Random
import unittest

from check import compile_source
from model import run
from postcheck import group_claims
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
LAB = ROOT / 'examples/echo'
GATE = (LAB / 'gate.aid').read_text(encoding='ascii')
WAVE = (LAB / 'wave.aid').read_text(encoding='ascii')
UNDO = (ROOT / 'verification/echo/undo.aid').read_text(encoding='ascii')
ZERO = 1 << 23
MASK = 2 * ZERO - 1
PITCH = 832 * 4
SIZE = 641 * PITCH
LAST_BASE = (1 << 64) - SIZE


def clip(value):
    return min(MASK, max(0, value))


class WaveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with group_claims(8):
            cls.wave = compile_source(WAVE + UNDO)

    def test_signed_stencil(self):
        rng = Random(197)
        for sample in range(64):
            past, north, row, south = ([rng.getrandbits(32) for _ in range(n)] for n in (32, 32, 34, 32))
            wall = [rng.randrange(8) == 0 for _ in past]
            if sample == 0:
                past, north, row, south = ([ZERO] * n for n in (32, 32, 34, 32))
            got = run(self.wave, 'advance', [past, north, row, south, list(map(int, wall))])
            expected = []
            for i, prev in enumerate(past):
                center = (row[i+1] & MASK) - ZERO
                neighbours = [row[i], row[i+2], north[i], south[i]]
                laplacian = sum((p & MASK) - ZERO - center for p in neighbours)
                # Python rounds ties to even. Every quarter here is exact.
                value = 2 * center - ((prev & MASK) - ZERO) + round(laplacian / 4)
                expected.append(ZERO if wall[i] else clip(ZERO + value))
            self.assertEqual(got['objects']['past'], expected)

    def test_absorption_and_pulse(self):
        for edge, inside, future in product((0, 1, ZERO, MASK, 0xffff_ffff), repeat=3):
            value = (inside & MASK) + round(((edge & MASK) - (future & MASK)) / 3)
            self.assertEqual(run(self.wave, 'absorb', [edge, inside, future])['result'], clip(value))
        for x, y in product(range(10), repeat=2):
            value = ZERO + 16 * max(0, 64 - x*x - y*y)**3
            self.assertEqual(run(self.wave, 'pulse', [x, y])['result'], value)

    def test_first_peak_and_ties(self):
        for values in product((0, ZERO, MASK), repeat=4):
            top = dict(pressure=ZERO, index=2)
            result = run(self.wave, 'peak', [list(values), 10239, top])
            m = max(values)
            self.assertEqual(result['result'], 4*m + 3 - values.index(m))
            expected = dict(pressure=m, index=40956 + values.index(m)) if m > ZERO else top
            self.assertEqual(result['objects']['top'], expected)

    def test_ring_spacing(self):
        for count in (*range(834), 0xffff_ffff):
            expected = 832 // count if count and 832 % count == 0 else 0
            self.assertEqual(run(self.wave, 'spacing', [count])['result'], expected)

    def test_clipping_is_not_invertible(self):
        self.assertEqual(run(self.wave, 'undo', [0, ZERO])['result'], 0)
        self.assertEqual(run(self.wave, 'undo', [MASK, ZERO])['result'], ZERO)


class GateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gate = compile_source(GATE)

    def check_arm(self, base, stamps, size, expected, reads):
        src = dict(row=dict(id=7, base=base), head=0xffff_ffff, next=0)
        cmd = dict(row=dict(last=33, id=1, frames=3, pitch=7), tail=91, next=92)
        log = dict(row=dict(id=1, bytes=7), tail=19, next=20)
        result = run(self.gate, 'arm', [src, cmd, log, dict(reads=list(stamps)), size])
        self.assertEqual(result['variant'], 'Arm.' + expected)
        self.assertEqual([e[1] for e in result['events'] if e[0] == 'acquire'], reads)
        if expected != 'Ok':
            self.assertEqual(result['slots'], dict(cmd=cmd, log=log))
            self.assertEqual(result['receipts']['src'], src)
            return
        self.assertEqual(result['slots']['cmd']['row'],
                         dict(id=7, last=base + SIZE - PITCH, frames=641, pitch=PITCH))
        self.assertEqual(result['slots']['log']['row'], dict(id=7, bytes=size))
        self.assertEqual([e[1:] for e in result['events'] if e[0] == 'release'],
                         [['cmd', 92], ['log', 20], ['src', 0]])

    def test_address_limits(self):
        for base in (1, LAST_BASE + 4, (1 << 64) - 4):
            self.check_arm(base, [], 0, 'BadAddress', [])
        self.check_arm(LAST_BASE, [0, 0, 0, 7, 7], SIZE, 'Ok',
                       ['generation'] * 4 + ['available', 'generation'])

    def test_histories_and_precedence(self):
        for stamps in product((0, 7, 8), repeat=5):
            n = next((i for i in range(4) if stamps[i]), None)
            for size in (SIZE - 1, SIZE, 0xffff_ffff):
                reads = ['generation'] * (4 if n is None else n + 1)
                if n is None:
                    expected = 'Busy'
                elif stamps[n] != 7:
                    expected = 'Stale'
                else:
                    reads.extend(['available', 'generation'])
                    if stamps[n+1] != 7:
                        expected = 'Changed'
                    else:
                        expected = 'Short' if size < SIZE else 'Ok'
                self.check_arm(4096, stamps, size, expected, reads)

    def test_reject_mutations(self):
        for original, wrong in [('limit TRIES exhausted', 'limit 3 exhausted'),
                                ('bytes >= BYTES', 'bytes > BYTES'),
                                ('acquire(generation) == stamp', 'stamp == stamp'),
                                ('stage cmd.last = last;', 'stage cmd.last = base;')]:
            with self.subTest(original=original):
                self.assertEqual(GATE.count(original), 1)
                with self.assertRaises(AidError) as caught:
                    compile_source(GATE.replace(original, wrong))
                self.assertEqual(caught.exception.code, 'E72')
