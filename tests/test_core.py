"""Portable conformance tests for Core 0.1. No LLVM needed."""
import unittest
from pathlib import Path
from check import compile_source
from model import run
from syntax import AidError, lex

ROOT = Path(__file__).resolve().parents[1]
MASK = (1 << 64) - 1
S = 'proc submit(q: slot<u64, 2>, x: u64) -> u32 uses [publish(q) on 0] { '
F = 'proc f(x: u64) -> u64 uses [] { '
V = 'proc f(a: view<u64, 8>, x: u64) -> u64 uses [read(a)] { '


def example(stem):
    return compile_source((ROOT / 'examples' / (stem + '.aid')).read_text(encoding="utf-8"))


def rejection(src, code):
    def test(self):
        with self.assertRaises(AidError) as err:
            compile_source(src)
        self.assertEqual(err.exception.code, code)
    return test


class LexerTests(unittest.TestCase):
    def test_positions_include_comments_blank_lines_and_final_whitespace(self):
        text = '\r\t a// ignored № 1\n\n 0x9_a\r\n\t ->  \t'
        self.assertEqual([(t.s, t.line, t.col) for t in lex(text)], [
            ('a', 1, 4), ('0x9_a', 3, 2), ('->', 4, 3), ('<eof>', 4, 8)
        ])
        self.assertEqual(list(lex(' ' * 65536))[0].col, 65537)
        self.assertEqual(list(lex('// αβ'))[0].col, 6)
        self.assertEqual(list(lex('\n' * 8192))[0].line, 8193)

    def test_illegal_character_stops_lazy_scan_at_its_own_column(self):
        for bad in ('\x00', '\v', '\f', '\u00a0', '\u2028', 'Я', '\\', '@', '?'):
            tokens = lex('  value // } unread\n\t ' + bad + ' next')
            self.assertEqual(next(tokens).s, 'value')
            with self.subTest(bad=bad), self.assertRaises(AidError) as error:
                next(tokens)
            exc = error.exception
            self.assertEqual((exc.code, exc.token.s, exc.token.line, exc.token.col), ('E01', bad, 2, 3))

    def test_division_after_a_comment_has_its_own_column(self):
        tokens = lex('  value // } unread\n\t / next')
        self.assertEqual(next(tokens).s, 'value')
        slash = next(tokens)
        self.assertEqual((slash.s, slash.line, slash.col), ('/', 2, 3))
        self.assertEqual(next(tokens).s, 'next')

    def test_consecutive_operators_and_partial_numbers_keep_their_boundaries(self):
        text = 'n!is V && a[0x1_f] >= 1_0 => a.b == 0x || q::p < 3..4; //'
        expected = 'n ! is V && a [ 0x1_f ] >= 1_0 => a . b == 0 x || q :: p < 3 .. 4 ; <eof>'
        self.assertEqual([t.s for t in lex(text)], expected.split())


class Negative(unittest.TestCase):
    pass


CASES = {
    'implicit_destruction': (S + 'return 1; }', 'E30'),
    'missing_field': (S + 'stage q[1] = x; publish q -> 0; }', 'E32'),
    'twice': (S + 'stage q[0] = 1; stage q[0] = 1; cancel q -> 1; }', 'E35'),
    'bad_status': (S + 'publish q -> 4; }', 'E31'),
    'fake_success': (S + 'cancel q -> 0; }', 'E33'),
    'out_of_range': (S + 'stage q[2] = 3; cancel q -> 5; }', 'E24'),
    'double_terminal': (S + 'cancel q -> 1; cancel q -> 2; }', 'E34'),
    'hidden_failure': (S + 'let y = add_checked(x, 1) else { return 7; } cancel q -> 1; }', 'E30'),
    'lost_branch': (S + 'if x == 0 { cancel q -> 2; } else { } }', 'E36'),
    'branch_leak': (S + 'guard x == 0 else {stage q[0] = x; cancel q -> 1;} stage q[1] = x; publish q -> 0;}', 'E32'),
    'slot_copy': (S + 'let tmp = q; cancel q -> 1; }', 'E13'),
    'slot_as_view': (S + 'let tmp = q[0]; cancel q -> 1; }', 'E20'),
    'missing_contract': (S.replace('publish(q) on 0','') + 'cancel q -> 1; }', 'E21'),
    'two_slots': ('proc f(a: slot<u32, 1>, b: slot<u32, 1>) -> u32 uses [] { return 1; }','E22'),
    'no_read_effect': (V.replace('read(a)','') + 'return a[0]; }','E21'),
    'acquire_requires_effect': ('proc f(a: signal<u64>) -> u64 uses [] { return acquire(a); }','E21'),
    'effect_on_scalar': (F.replace('[]','[read(x)]') + 'return 0; }','E20'),
    'bad_index': (V + 'return a[x]; }','E24'),
    'off_by_one': (V + 'guard x <= 8 else {return 1;} return a[x]; }','E24'),
    'overflow': (F + 'return x + 1; }', 'E16'),
    'underflow': (F + 'return x - 1; }', 'E16'),
    'too_wide': (F + 'return bits(x, 63, 2); }', 'E14'),
    'zero_width': (F + 'return bits(x, 0, 0); }', 'E14'),
    'shift_const': (F + 'return x << 64; }', 'E15'),
    'shift_input': (F + 'return x >> x; }', 'E15'),
    'shadowing': (F + 'let x = x; return x; }', 'E11'),
    'mix_widths': ('proc f(x: u32) -> u64 uses [] { return x; }', 'E12'),
    'bool_guard': (F + 'guard x else { return 1; } return 0; }', 'E12'),
    'integer_as_bool': (F + 'guard 1 else {return 0;} return x;}', 'E10'),
    'bool_return': (F + 'return x == 0; }', 'E12'),
    'unknown_identifier': (F + 'return y; }', 'E13'),
    'overflow_constant': (F + 'return 0x1_0000_0000_0000_0000; }','E10'),
    'junk_character': (F + 'return @; }', 'E01'),
    'unknown_effect': (F.replace('[]','[log(x)]') + 'return 0; }', 'E05'),
    'same_effects': (S.replace('on 0]', 'on 0, publish(q) on 0]') + 'cancel q -> 1; }','E23'),
    'missing_end': (F + 'let v = 1; }', 'E36'),
    'call': (F + 'return f(x); }', 'E78'),
    'empty': ('', 'E02'),
    'false_refinement': (F + 'guard x < 5 else {return x + 1;} return 0;}', 'E16'),
    'duplicate_fn': ((F + 'return x;}') * 2, 'E11'),
    'ambiguous_status': ('proc f(q: slot<u32, 1>, code: u32) -> u32 uses [publish(q) on 0] {cancel q -> code;}','E33'),
}
for key, (src, code) in CASES.items():
    setattr(Negative, 'test_' + key, rejection(src, code))


class Positive(unittest.TestCase):
    def test_ipc_frozen_ir(self):
        self.assertEqual(example('ipc').ir.encode(), (ROOT/'verification/ipc.ll').read_bytes())

    def test_ipc_edges(self):
        m = example('ipc')
        for ctl, expected in ((0, 0), (0x43, 0), (0x44, MASK), (0x80, MASK),
                              (0x8000, 1), (0xffc0, 256), (0xffff, MASK)):
            r = run(m, 'ipc_extra', [(ctl << 16) | 0x123456780000ffff])
            self.assertEqual(r['result'], expected)

    def test_ring_bytes(self):
        m = example('ring')
        sizes = {1 << n: 64 + (128 << n) for n in range(9)}
        for i in [*range(1025), 1 << 63, MASK]:
            self.assertEqual(run(m, 'ring_bytes', [i])['result'], sizes.get(i, 0))

    def test_stage_and_cancel(self):
        m = example('ring')
        q = dict(row=[31]*8, tail=99, next=100)
        bad = run(m, 'post_signal', [q, 11, 1 << 32, 2])
        self.assertEqual(bad, dict(result=1, slots={'q':q}, events=[['cancel','q']]))
        ok = run(m, 'post_signal', [q, 11, 12, 2])
        self.assertEqual(ok['slots']['q']['row'], [28,11,12,2,0,0,0,0])
        self.assertEqual(ok['events'], [['write','q',i] for i in range(8)] + [['release','q',100]])
        self.assertEqual(ok['result'], 0)
        self.assertEqual(q['row'], [31]*8)

    def test_read(self):
        m = example('memory')
        arr = list(range(1, 9))
        for i in [*range(12), MASK]:
            got = run(m, 'peek', [arr, i])
            self.assertEqual(got['result'], i + 1 if i < 8 else 0)
            self.assertEqual(len(got['events']), int(i < 8))

    def test_acquire(self):
        self.assertEqual(run(example('memory'),'distance',[0, 1])['result'], 0xffffffff)

    def test_checked_ops(self):
        for fn, a, b, expected in (('add', MASK, 1, 42), ('sub', 3, 5, 42), ('mul', MASK, 2, 42),
                                    ('add', 8, 7, 15), ('sub', 8, 7, 1), ('mul', 8, 7, 56)):
            src = F + f'let y = {fn}_checked(x, {b}) else {{ return 42; }} return y; }}'
            self.assertEqual(run(compile_source(src), 'f', [a])['result'], expected)

    def test_precedence_and_wrap(self):
        cases = [('x +% 1', MASK, 0), ('x -% 2', 1, MASK), ('x *% 2', MASK, MASK-1),
                 ('x | 1 + 2 * 3', 8, 15), ('x << 1', MASK, MASK-1), ('x ^ 0xff & 3', 1, 2)]
        for expr, x, expected in cases:
            m = compile_source(F + f'return {expr}; }}')
            self.assertEqual(run(m, 'f', [x])['result'], expected)

    def test_other_edge(self):
        m = compile_source(F + 'if x >= 64 {return 1;} else {return 1 << x;} }')
        self.assertEqual(run(m, 'f', [63])['result'], 1 << 63)

    def test_reject_bad_model_inputs(self):
        m = example('memory')
        for args in ([0], [1<<32,0], [True,0], [-1,0]):
            with self.assertRaises(ValueError):
                run(m, 'distance', args)

    def test_status_not_zero(self):
        m = compile_source('proc f(q: slot<u32, 1>, c: u32) -> u32 uses [publish(q) on 7] {'
                           'if c == 7 {stage q[0] = c; publish q -> c;} else {cancel q -> 0;} }')
        q = dict(row=[0],tail=2,next=3)
        self.assertEqual(run(m,'f',[q,7])['slots']['q']['tail'], 3)
        self.assertEqual(run(m,'f',[q,8])['slots']['q']['tail'], 2)

    def test_shift_range(self):
        m = compile_source(F + 'guard x < 64 else {return 0;} return 1 << x; }')
        self.assertEqual(run(m, 'f', [63])['result'], 1 << 63)


class Profiles(unittest.TestCase):
    def test_wasm_check(self):
        with self.assertRaisesRegex(AidError, 'E07'):
            compile_source(S + 'cancel q -> 1;}', 'wasm32')

    def test_reserved_symbol(self):
        with self.assertRaisesRegex(AidError, 'E06'):
            compile_source('proc memset() -> u32 uses [] {return 1;}')

    def test_context(self):
        m = compile_source('proc f(x: u32) -> u32 uses [] { let a: u32 = 1; guard 0 < x else {return 0;} '
                           'let b: u32 = add_checked(0, x) else {return a;} return x - 1; }')
        self.assertEqual(run(m,'f',[5])['result'],4)
        self.assertEqual(run(m,'f',[0])['result'],0)

    def test_cancel_after_acquire(self):
        m = compile_source('proc f(q: slot<u32, 1>, s: signal<u32>) -> u32 uses [publish(q) on 0, acquire(s)] {'
                           'stage q[0] = acquire(s); cancel q -> 1; }')
        q = dict(row=[5],tail=1,next=2)
        r = run(m, 'f', [q, 7])
        self.assertEqual(r['events'], [['acquire','s'],['cancel','q']])
        self.assertEqual(r['slots']['q'], q)
