"""A frame is an explicit, exhaustive policy over nominal fields."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from check import compile_source
from library.frames import generate, main
from model import run
from solver_bridge import Unknown
from syntax import AidError, MAX_WALK

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT / 'examples/models/rewind.schema'
SCHEMA = FILE.read_text(encoding='ascii')
ARGS = dict(state='Player', frame='Frame', pages=3, keep=('credits',))
MIXED = """
enum Mode:u32 { A=0; B=1; }
value class Lane(u32) in 0..4;
record Player{a:f32;b:f64;mode:Mode;cell:Lane;credits:u64;last:f32;}
record Frame{a:float;b:double;mode:Mode;cell:Lane;}
"""


def make(schema=SCHEMA, **overrides):
    cfg = {**ARGS, **overrides}
    return generate(schema, **cfg)


def program(schema, result):
    return schema + '\n' + result.helpers + '\n' + result.round_trip


class Projection(unittest.TestCase):
    def test_round_trip_visits_only_the_selected_page(self):
        pair = make()
        self.assertEqual(pair.copied, ('score', 'position'))
        self.assertEqual(pair.kept, ('credits',))
        m = compile_source(program(SCHEMA, pair))
        self.assertEqual(list(m.exports), ['frame_round_trip'])
        player = dict(position=12, score=-(1 << 63), credits=1)
        frames = [dict(position=i, score=13 + i) for i in range(3)]
        for page in [0, 1, 2, 3, 0xFFFF_FFFF]:
            r = run(m, 'frame_round_trip', [player, frames, page], store_values=True)
            self.assertEqual(r['result'], int(page >= 3))
            expected = frames.copy()
            if page < 3:
                expected[page] = dict(score=player['score'], position=12)
                stores = [row for row in r['events'] if row[0] == 'store']
                self.assertEqual(
                    [row[1:-1] for row in stores],
                    [
                        ['frames', page, 'score'],
                        ['frames', page, 'position'],
                        ['s', 'score'],
                        ['s', 'position'],
                    ],
                )
            else:
                self.assertEqual(r['events'], [])
            self.assertEqual(r['objects'], dict(s=player, frames=expected))

    def test_load_uses_present_credit_and_past_position(self):
        pair = make(save='record_turn', restore='return_to')
        src = (
            SCHEMA
            + pair.helpers
            + """
proc go(s:edit Player, f:loan buffer<Frame,3>)->u32
    uses[read(s), write(s), read(f)]
    ensures[s.credits == old(s.credits),s.score==f[2].score,s.position==f[2].position] {
    return return_to(&mut s,&f,2);
}"""
        )
        p = dict(score=81, position=23, credits=0)
        rows = [dict(score=-n, position=n) for n in range(3)]
        got = run(compile_source(src), 'go', [p, rows])
        self.assertEqual(got['objects']['s'], dict(score=-2, position=2, credits=0))

    def test_nominal_fields_float_nan_and_signed_zero(self):
        pair = make(MIXED, keep=['last', 'credits'], pages=1)
        self.assertEqual(pair.kept, ('credits', 'last'))
        m = compile_source(program(MIXED, pair))
        p = dict(a='nan', b=-0.0, cell=3, mode=1, credits=2**64 - 1, last='nan')
        r = run(m, 'frame_round_trip', [p, [dict(a=0, b='inf', mode=0, cell=0)], 0])
        self.assertEqual(r['objects']['s'], p)
        self.assertEqual(r['objects']['frames'][0], {k: p[k] for k in pair.copied})
        self.assertEqual(math.copysign(1, r['objects']['frames'][0]['b']), -1.0)
        self.assertIn('equal_or_both_nan(s.last, old(s.last))', pair.helpers)

    def test_policy_must_be_exhaustive_and_disjoint(self):
        for keep, issue in [
            ([], 'without a policy'),
            (('credits', 'position'), 'both lists'),
            (('credits', 'missing'), 'unknown retained'),
            (['credits', 'credits'], 'distinct'),
            (['credits', 1], 'distinct'),
            ('credits', 'distinct'),
        ]:
            with self.subTest(keep=keep), self.assertRaisesRegex(ValueError, issue):
                make(keep=keep)
        with self.assertRaisesRegex(ValueError, 'timer'):
            make(SCHEMA.replace('credits:', 'timer:u64; credits:'))
        full = make(keep=[], frame='Player')
        self.assertEqual(full.kept, ())
        self.assertEqual(full.copied, ('position', 'score', 'credits'))

    def test_same_width_does_not_make_two_domains_interchangeable(self):
        for wrong in ['cell:u32;', 'mode:u32;', 'a:u32;', 'b:i64;', 'another:u32;']:
            original = {'c': 'cell:Lane;', 'm': 'mode:Mode;', 'a': 'a:float;', 'b': 'b:double;'}[wrong[0]]
            left, right = MIXED.split('record Frame')
            with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, 'nominal type'):
                make(left + 'record Frame' + right.replace(original, wrong), keep=['credits', 'last'])
        with self.assertRaisesRegex(ValueError, 'nominal type'):
            make(
                'enum Other:u32 { A=0; B=1; }'
                + MIXED.replace('mode:Mode;cell:Lane;}', 'mode:Other;cell:Lane;}'),
                keep=['credits', 'last'],
            )

    def test_unrelated_code_invalid_names_and_invalid_sizes(self):
        for options in [
            dict(state='Miss'),
            dict(frame='A::Page'),
            dict(save=''),
            dict(save='x()'),
            dict(restore='bad name'),
            dict(restore='save_page'),
            dict(save='frame_round_trip'),
        ]:
            with self.subTest(options=options), self.assertRaises(ValueError):
                make(**options)
        for pages in [0, False, True, -1, 3.0, '3', MAX_WALK + 1, 2**32]:
            with self.subTest(pages=pages), self.assertRaisesRegex(ValueError, 'pages'):
                make(pages=pages)
        with self.assertRaisesRegex(ValueError, 'separately'):
            make(SCHEMA + 'proc other()->u32 uses[]{return 0;}')
        large = make(pages=MAX_WALK)
        self.assertEqual(len(large.helpers.splitlines()), len(make(pages=1).helpers.splitlines()))

    def test_edited_bodies_are_reproved(self):
        text = program(SCHEMA, make())
        save = 'frames[page].score = s.score;'
        restore = 's.score = frames[page].score;'
        for old, new in [
            (save, ''),
            (save, 'frames[0].score=0;' + save),
            (save, 'frames[0].score=s.score;'),
            (restore, 's.score=frames[0].score;'),
            (restore, 's.credits=2;' + restore),
        ]:
            self.assertEqual(text.count(old), 1)
            with self.subTest(new=new), self.assertRaises(AidError) as err:
                compile_source(text.replace(old, new))
            self.assertEqual(err.exception.code, 'E72')
        with self.assertRaises(AidError) as err:
            compile_source(text.replace('guard page < 3 else return 1;', ''))
        self.assertEqual(err.exception.code, 'E76')

    def test_cli_writes_only_after_checks_and_never_replaces(self):
        base = [str(FILE), '--state', 'Player', '--frame', 'Frame', '--pages', '3', '--keep', 'credits']
        with TemporaryDirectory() as d:
            output = Path(d) / 'result.aid'
            args = [*base, '--example', '-o', str(output)]
            with redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()) as err:
                with patch('solver_bridge.solve', side_effect=Unknown(0, 'deadline')):
                    self.assertEqual(main(args), 1)
                self.assertIn('E74', err.getvalue())
                self.assertFalse(output.exists())
                self.assertEqual(main(args), 0)
                data = output.read_text(encoding='ascii')
                self.assertIn('frame_round_trip', compile_source(data).exports)
                self.assertEqual(main([*base, '-o', str(output)]), 1)
                self.assertEqual(output.read_text(), data)
                self.assertEqual(out.getvalue(), '')
                self.assertEqual(main(base), 0)
                self.assertEqual(out.getvalue(), make().helpers)
