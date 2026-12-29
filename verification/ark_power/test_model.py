"""Small independent controls for the host oracle. No VM or external fixture needed."""

from itertools import combinations
import unittest

from .cases import can_decode, cuts, STATUS, STEP, verify_trace
from .vm import BANK, PAGE


class PowerTests(unittest.TestCase):
    def test_only_unflushed_sectors_can_disappear(self):
        stable = bytes([0xCD]) * BANK
        current = stable + bytes(BANK)
        prefixes = {current}
        count = 0
        for stop, action in enumerate('SWWWWWWWWFWWWWFA'):
            if action == 'W':
                i = current.index(b'\x00', BANK)
                word = bytes([stop]) * PAGE

                def write(data):
                    return data[:i] + word + data[i + PAGE :]

                current = write(current)
                prefixes |= {write(image) for image in prefixes}
            if action == 'F':
                prefixes = {current}
            choices = list(cuts(current, stop))
            self.assertEqual(len(prefixes), len(choices))
            self.assertEqual({img for _, img, _ in choices}, prefixes)
            for _, img, generation in choices:
                self.assertEqual(generation, 42 if any(img[BANK + 8 * PAGE :]) else 41)
            count += len(choices)
        self.assertEqual(count, 544)

    def test_two_independent_failure_modes(self):
        self.assertFalse(can_decode((8, 9, 10, 11)))
        self.assertFalse(can_decode((0, 1, 2, 7)))
        self.assertTrue(can_decode((0, 1, 2, 8)))
        self.assertTrue(all(can_decode(rows) for rows in combinations(range(12), 3)))
        self.assertEqual(sum(not can_decode(rows) for rows in combinations(range(12), 4)), 15)

    def test_trace_does_not_authorize_an_early_or_wrong_ack(self):
        requests = [(16 + i, 0, 0, 0) for i in range(14)]
        replies = [(16 + i, 0, 0) for i in range(14)]
        transitions = [0] * 7 + [1, 1] + [0] * 3 + [1, 2]
        data = STATUS.pack(14, 5, 1, 1, 42, 29) + b''.join(
            STEP.pack(*request, *reply, status)
            for request, reply, status in zip(requests, replies, transitions, strict=True)
        )
        self.assertEqual(verify_trace(data, 15, requests, replies), (15, 5))
        with self.assertRaisesRegex(ValueError, 'phase or ACK'):
            verify_trace(data, 14, requests, replies)
        for offset in (0, 8, 16, 24, 32, 40, 48, 80, len(data) - 8):
            bad = bytearray(data)
            bad[offset] ^= 1
            with self.assertRaises(ValueError):
                verify_trace(bad, 15, requests, replies)
        with self.assertRaises(ValueError):
            verify_trace(data[:-8], 15, requests, replies)
