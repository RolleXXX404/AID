"""Independent of external Strata files or Rust and target compilers."""

from unittest import TestCase

from check import compile_source
from model import run
from verification.handoff import Stage, verify
from verification.strata import prefix


class PrefixTests(TestCase):
    @classmethod
    def setUpClass(cls):
        text = prefix.SOURCE.read_text(encoding='ascii')
        module = compile_source(text)
        cls.module = module
        cls.stages = {name: Stage.bind(text, module, name) for name in module.exports}
        cls.units = {name: (text, module) for name in module.exports}

    def test_exact_completion_after_crossing_a_page(self):
        plan, contract = prefix.flow(self.stages, 9)
        self.assertEqual(verify(plan, contract)['words'], 362)
        for live in (0, 1):
            complete = prefix.run(plan, self.units, prefix.memory(9, active=live), 9)
            self.assertEqual(complete['storage']['choice'], [live ^ 1])
            for bad in (
                dict(declared=8),
                dict(override={8: 768}),
                dict(override={8: (197 * 7 + 31) % 768}),
            ):
                result = prefix.run(plan, self.units, prefix.memory(9, active=live, **bad), 9)
                self.assertEqual((result['stop'], result['storage']['choice']), ('reject', [live]))

    def test_stale_claim_and_status_bypasses(self):
        report = prefix.controls(self.stages, self.units)
        self.assertEqual(len(report['rejected']), 5)
        self.assertEqual(report['forgery']['original']['stop'], 'reject')
        self.assertEqual(report['forgery']['modified']['stop'], 'switch')

    def test_invalid_state_rejected_without_writing(self):
        row = [767, 0, 0, 1, 0, 5, 767, 0]
        for n, waiting, seen, masked in ((384, 0, 384, 0), (1, 2, 1, 0), (1, 0, 2, 0), (1, 0, 1, 1 << 31)):
            ledger = [0] * 23 + [masked, waiting, seen]
            out = run(self.module, 'append_row', [ledger, row, n])
            self.assertNotEqual(out['result'], 0)
            self.assertEqual(out['objects']['state'], ledger)
            self.assertFalse(any(ev[0] == 'store' for ev in out['events']))

    def test_different_positions_on_both_sides_of_each_word_boundary(self):
        state = [0] * 26
        for index, pos in enumerate(p for limit in range(32, 768, 32) for p in (limit - 1, limit)):
            out = run(self.module, 'append_row', [state, [pos] * 8, index])
            self.assertEqual(out['result'], 0)
            state = out['objects']['state']
            self.assertEqual(sum(v.bit_count() for v in state[:24]), index + 1)
            self.assertEqual(state[24:], [index + 1, index + 1])
