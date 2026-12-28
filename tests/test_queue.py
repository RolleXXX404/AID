"""Portable checks of the AID Rings examples with no Rust or LLVM dependencies."""
from itertools import permutations
from pathlib import Path
import unittest

from check import compile_source
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
MASK = (1 << 32) - 1
QUEUE = compile_source((ROOT / 'examples/queue.aid').read_text(encoding='utf-8'))
RING = compile_source((ROOT / 'examples/ring.aid').read_text(encoding='utf-8'))


def result(name, *args):
    return run(QUEUE, name, list(args))['result']


class QueueTests(unittest.TestCase):
    def test_all_capacities_and_wrap(self):
        for power in range(9):
            n = 1 << power
            head = (1 << 32) - n
            for used in range(2 * n + 2):
                ticket = (head + used) & MASK
                self.assertEqual(result('sq_space', head, ticket, n), max(n - used, 0))
                self.assertEqual(result('cq_space', head, ticket, n), max(2 * n - used, 0))
                self.assertEqual(result('sq_offset', ticket, n), 64 + 64 * (ticket % n))
                cq = result('cq_offset', ticket, n)
                self.assertEqual(cq, 64 + n * 64 + 32 * (ticket % (2 * n)))
                self.assertLessEqual(cq + 32, run(RING, 'ring_bytes', [n])['result'])

    def test_invalid_capacity_never_reads_head(self):
        for n in (0, 3, 5, 127, 255, 257, 512, MASK):
            for side in ('sq', 'cq'):
                self.assertEqual(result(side + '_offset', 42, n), 0)
                snap = run(QUEUE, side + '_space', [42, 42, n])
                self.assertEqual(snap, dict(result=0, events=[], slots={}))

    def test_distance_is_not_an_unbounded_reservation(self):
        for side in ('sq', 'cq'):
            self.assertEqual(result(side + '_space', 1, 0, 256), 0)
            self.assertEqual(result(side + '_space', 0, 513, 256), 0)
        self.assertEqual(result('sq_space', MASK - 1, 1, 8), 5)
        self.assertEqual(result('cq_space', MASK - 1, 1, 8), 13)

    def test_wakeup_only_observes_low_bit(self):
        for flags in (0, 1, 2, 3, MASK - 1, MASK):
            snap = run(QUEUE, 'need_wakeup', [flags])
            self.assertEqual(snap['result'], flags & 1)
            self.assertEqual(snap['events'], [['acquire', 'flags']])

    def test_completion_publication_order(self):
        words = [42, 0xffff_ffff, 1 << 63, (1 << 64) - 1]
        q = dict(row=[9] * 4, tail=MASK, next=0)
        snap = run(QUEUE, 'post_completion', [q, words])
        self.assertEqual(snap['result'], 0)
        self.assertEqual(snap['slots']['q'], dict(row=words, tail=0, next=0))
        self.assertEqual(q['row'], [9] * 4)
        self.assertEqual(snap['events'], [['read', 'words', i] for i in range(4)]
                         + [['write', 'q', i] for i in range(4)] + [['release', 'q', 0]])

    def test_removed_completion_field(self):
        src = (ROOT / 'examples/queue.aid').read_text().replace('stage q[1] = words[1];', '')
        with self.assertRaisesRegex(AidError, 'E32'):
            compile_source(src)


def misses(*, recheck=True, client_order=True, service_order=True):
    """Four-event order model, not an implementation of a weak memory architecture.

    P = publish, F = client reads flags, A = arm sleep, R = service rechecks SQ.
    A wakeup requested after the flag is visible stays pending until received.
    The initial empty observation precedes this small window.
    """
    examined, missed = 0, []
    for order in permutations('PFAR'):
        if client_order and order.index('P') > order.index('F'):
            continue
        if service_order and order.index('A') > order.index('R'):
            continue
        examined += 1
        tail = MASK
        flags = 0
        ready = wake = False
        for step in order:
            if step == 'P':
                slot = dict(row=[0] * 8, tail=tail, next=0)
                reply = run(RING, 'post_signal', [slot, 42, 1, 2])
                tail = reply['slots']['q']['tail']
            elif step == 'A':
                flags |= 1
            elif step == 'F':
                wake = bool(result('need_wakeup', flags))
            elif recheck:
                ready = tail != MASK
        if not (ready or wake):
            missed.append(''.join(order))
    return examined, missed


class WakeupOrderTests(unittest.TestCase):
    def test_ordered(self):
        self.assertEqual(misses(), (6, []))

    def test_negative_controls(self):
        self.assertEqual(misses(recheck=False), (6, ['PFAR']))
        self.assertEqual(misses(client_order=False), (12, ['FARP']))
        self.assertEqual(misses(service_order=False), (12, ['RPFA']))
