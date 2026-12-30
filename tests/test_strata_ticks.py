"""Replay the numerical part of the bounded witness without external input."""

from itertools import product
import json
from pathlib import Path
from unittest import TestCase

from verification.strata import MANIFEST
from verification.strata.progress import aggregate
from verification.strata.ticks import CELLS, INF, breadth_first, neighbors, winner

REPORT = Path(__file__).resolve().parents[1] / 'verification/logs/2026-12-30-strata-progress.json'


class StrataTicksTests(TestCase):
    def test_distance_reference_and_borders(self):
        for dock in (0, 34, 714, 767):
            d = breadth_first([0] * CELLS, dock)
            for cell in range(CELLS):
                self.assertEqual(d[cell], abs(cell % 32 - dock % 32) + abs(cell // 32 - dock // 32))
                for q in neighbors(cell):
                    if q != CELLS:
                        self.assertEqual(abs(d[q] - d[cell]), 1)
            self.assertEqual(d[-1], INF)

    def test_free_closer_neighbor_is_sufficient(self):
        vectors = ((2, 4, 1, 7), (0, INF, 2, 3), (7, 5, 4, 2), (4, INF, 3, 4))
        for dist, mask, age, rotation, current in product(
            vectors, range(16), (0, 2, 3, 4), range(4), range(1, 8)
        ):
            k = winner(dist, mask, age, rotation, current)
            better = any(not (mask >> i) & 1 and v < current for i, v in enumerate(dist))
            if better:
                self.assertLess(k, 4)
                self.assertLess(dist[k], current)
            elif age < 3:
                self.assertEqual(k, 4)
            if k != 4:
                self.assertEqual((mask >> k) & 1, 0)

    def test_replay_first_round_trip_and_all_decisions(self):
        d = json.loads(REPORT.read_text())
        self.assertEqual(d['manifest'], MANIFEST)
        frames = d['trace']['frames']
        for before, after, decision in zip(frames[:2], frames[1:], d['decisions'], strict=True):
            for i, event in enumerate(decision['actors']):
                self.assertEqual(before[i][0], event['source'])
                self.assertEqual(after[i][0], event['accepted'])
                self.assertEqual(after[i][5], event['wait'])
                if event['task'] == 1:
                    self.assertEqual(winner(*event['inputs']), event['direction'])
        k = d['trace']['id']
        a, b = [t['actors'][k] for t in d['decisions']]
        self.assertEqual((a['source'], a['accepted'], b['accepted']), (170, 169, 170))
        self.assertEqual((a['inputs'][-1], a['distance'], b['distance']), (17, 18, 17))
        self.assertEqual((a['inputs'][2], a['wait'], b['wait']), (3, 0, 0))
        data = list(a['inputs'])
        data[1] = 0
        self.assertEqual(winner(*data), 2)
        for proof in d['queries'].values():
            self.assertEqual((proof['condition'], proof['cause']), (27, 'false'))

    def test_medians_include_unfinished_work_separately(self):
        d = json.loads(REPORT.read_text())
        rows = d['samples']
        self.assertEqual(len(rows), 90)
        self.assertEqual(aggregate(rows), d['medians'])
        for key, amount in d['totals'].items():
            if key == 'transitions':
                self.assertEqual(sum(r['n'] for r in rows) * d['ticks_per_run'], amount)
            else:
                self.assertEqual(sum(r[key] for r in rows), amount)
        self.assertTrue(all(x['started'] == x['deliveries'] + x['unfinished'] for x in rows))
