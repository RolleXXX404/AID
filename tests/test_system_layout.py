"""Fixed records and nominal addresses, without a solver or machine backend."""

from dataclasses import replace
from pathlib import Path
import unittest

from abi import describe, interface
from check import compile_source
from flowcheck import InvalidGraph, verify_graph
from model import run
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
LAYOUT = (ROOT / 'examples/systems/layout.aid').read_text(encoding='ascii')
BASE = 'address Phys:u64; address Bus:u64; '
OFF = (
    BASE
    + """proc bump(x:Phys,n:u64)->Phys uses[]{
    let y:Phys=offset_checked(x,n) else {return x;} return y;}"""
)
MAX = 2**64 - 1


class SystemLayoutTests(unittest.TestCase):
    def reject(self, text, code):
        with self.assertRaises(AidError) as err:
            compile_source(text)
        self.assertEqual(err.exception.code, code, err.exception)

    def test_fixed_record_abi(self):
        module = compile_source(LAYOUT)
        rec = module.records['Cell']
        self.assertTrue(rec.fixed)
        self.assertEqual((rec.size, rec.alignment), (64, 64))
        self.assertEqual(rec.padding, (0, 8, 12, 24, 28, 40, 44, 52, 56, 60))
        self.assertEqual(module.ir.count('store i32 0, ptr'), 10)
        desc = describe(module)
        self.assertEqual(desc['version'], 3)
        self.assertEqual(desc['records'][0]['layout'], 'fixed')
        self.assertEqual(desc['procedures'][0]['arguments'][0]['alignment'], 64)
        self.assertIn('_Alignas(64) unsigned char aid_gap_0[4];', interface(module, 'c'))
        self.assertIn('#[repr(C, align(64))]', interface(module, 'rust'))
        self.assertIn('pub aid_gap_52: [u8; 12]', interface(module, 'rust'))

    def test_declared_layout_rules(self):
        for old, new, code in [
            ('= 64;', '= 63;', 'E56'),
            ('= 64;', '= 8192;', 'E56'),
            ('align = 64', 'align = 12', 'E56'),
            ('align = 64', 'align = 4', 'E57'),
            ('at 4', 'at 6', 'E57'),
            ('at 16', 'at 0', 'E57'),
            ('at 32', 'at 16', 'E57'),
            ('at 48', 'at 64', 'E57'),
            ('at 48', 'at 0xffff_ffff_ffff_ffff', 'E57'),
            ('at 48', '', 'E56'),
            ('layout(size = CELL_BYTES, align = 64)', '', 'E56'),
        ]:
            with self.subTest(old=old, new=new):
                self.reject(LAYOUT.replace(old, new, 1), code)

    def test_independent_layout_recheck(self):
        module = compile_source(LAYOUT)
        p = module.procs['write_cell']
        token, ty = p.params[0]
        r = ty.record
        for bad in (
            replace(r, padding=()),
            replace(r, alignment=4),
            replace(r, size=16),
            replace(r, fields=(r.fields[0], replace(r.fields[1], offset=4), *r.fields[2:])),
        ):
            params = [(token, replace(ty, record=bad)), *p.params[1:]]
            with self.assertRaises(InvalidGraph):
                verify_graph(replace(p, params=params), module.graphs[p.name.s], module.target)

    def test_address_spaces_and_overflow(self):
        for target in ('aarch64', 'riscv64', 'x86_64', 'wasm32'):
            module = compile_source(OFF, target)
            self.assertIn('@llvm.uadd.with.overflow.i64', module.ir)
            for x, n, y in [(0, MAX, MAX), (MAX, 1, MAX), (MAX - 3, 4, MAX - 3), (17, 42, 59)]:
                out = run(module, 'bump', [x, n])
                self.assertEqual((out['result'], out['address_space']), (y, 'Phys'))
                self.assertNotIn('variant', out)
            with self.assertRaises(ValueError):
                run(module, 'bump', [-1, 0])
        self.assertIn('pub struct Aid_Phys(pub u64)', interface(compile_source(OFF), 'rust'))

    def test_provenance_cannot_be_forged(self):
        for old, new, code in [
            ('return y;', 'return 0;', 'E55'),
            ('return y;', 'return raw(y);', 'E55'),
            ('return y;', 'return code(y);', 'E58'),
            ('n:u64', 'n:Bus', 'E55'),
            ('offset_checked', 'add_checked', 'E55'),
            ('y:Phys', 'y:Bus', 'E58'),
            ('x:Phys', 'x:u64', 'E58'),
            ('return y;', 'return y +% 1;', 'E55'),
        ]:
            with self.subTest(new=new):
                self.reject(OFF.replace(old, new), code)
        self.reject(
            BASE + 'proc f(a:Phys,b:Bus)->u64 uses[]{let n=distance_checked(a,b) else{return 0;}return n;}',
            'E55',
        )
        self.reject(BASE + 'proc f(x:u64)->u64 uses[]{return raw(x);}', 'E58')

    def test_invalid_space_in_graph(self):
        m = compile_source(OFF)
        graph = m.graphs['bump']
        block = graph.blocks[0]
        end = replace(block.end, result=replace(block.end.result, domain=m.domains['Bus']))
        with self.assertRaisesRegex(InvalidGraph, 'address'):
            verify_graph(
                m.procs['bump'],
                replace(graph, blocks=(replace(block, end=end), *graph.blocks[1:])),
                m.target,
            )

    def test_maximum_padding_and_name_collision(self):
        src = 'record X layout(size=4096,align=64,){aid_gap_0:u32 at 4092;} proc f(v:X,)->u32 uses[read(v),]{return v.aid_gap_0;}'
        m = compile_source(src)
        self.assertIn('aid_gap_0_[4092]', interface(m, 'c'))
        self.assertIn('pub aid_gap_0_: [u8; 4092]', interface(m, 'rust'))
        self.assertEqual(run(m, 'f', [{'aid_gap_0': 42}])['result'], 42)
