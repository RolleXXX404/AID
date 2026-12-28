"""Public module interfaces and the corresponding LLVM calling conventions."""
import json
from pathlib import Path
import subprocess
import sys
import unittest

from abi import describe, interface
from check import compile_source

ROOT = Path(__file__).resolve().parents[1]
MIXED = '''proc send(seq:u32, data:view<u64,2>, q:slot<u32,1>, flag:signal<u64>)
    -> u32 uses [read(data), acquire(flag), publish(q) on 7] {
    stage q[0] = seq;
    publish q -> 7;
}'''


class AbiTests(unittest.TestCase):
    def test_expanded_slot_in_middle(self):
        module = compile_source(MIXED, 'riscv64')
        data = describe(module)
        self.assertEqual((data['format'], data['version']), ('aid.module', 1))
        self.assertEqual(data['supported_targets'], ['aarch64', 'riscv64', 'x86_64'])
        self.assertEqual(data['target']['calling_convention'], 'LP64')
        proc, = data['procedures']
        self.assertEqual(len(proc['parameters']), 4)
        args = proc['arguments']
        self.assertEqual([arg['role'] for arg in args],
                         ['value', 'view', 'row', 'tail', 'next', 'signal'])
        self.assertEqual([arg['source'] for arg in args], ['seq', 'data', 'q', 'q', 'q', 'flag'])
        self.assertEqual([arg['name'] for arg in args],
                         ['p0', 'p1', 'p2', 'p2tail', 'p2next', 'p3'])
        self.assertEqual(args[2]['bytes'], 4)
        self.assertEqual((args[1]['bytes'], args[1]['alignment']), (16, 8))
        self.assertTrue(args[3]['writable'] and args[3]['atomic'])
        self.assertFalse(args[5]['writable'])
        self.assertTrue(args[5]['atomic'])
        self.assertEqual(args[4]['extension'], 'signext')
        self.assertEqual(proc['result']['extension'], 'signext')
        self.assertEqual(proc['effects'][1]['ordering'], 'acquire')
        self.assertEqual(proc['effects'][2]['ordering'], 'release')
        self.assertIn('define signext i32 @send(i32 signext %p0, ptr %p1, ptr %p2, '
                      'ptr %p2tail, i32 signext %p2next, ptr %p3)', module.ir)

    def test_other_native_profiles(self):
        for target in ('aarch64', 'x86_64'):
            module = compile_source(MIXED, target)
            proc, = json.loads(interface(module))['procedures']
            self.assertIsNone(proc['result']['extension'])
            self.assertIsNone(proc['arguments'][4]['extension'])
            self.assertNotIn('signext', module.ir)
            self.assertEqual(interface(module), interface(compile_source(MIXED, target)))

    def test_contract_retains_full_u64(self):
        source = '''proc f(q:slot<u32,1>)->u64 uses[publish(q) on 0xffff_ffff_ffff_ffff] {
            cancel q -> 0;
        }'''
        contract = json.loads(interface(compile_source(source)))['procedures'][0]['effects'][0]
        self.assertEqual(contract['success'], '18446744073709551615')

    def test_wire_ranges_and_wasm_pointer(self):
        module = compile_source('''wire W:u64 { a:0..32; _:32..64; }
            proc f(v:view<u64,2>)->u64 uses[read(v)] {return W.a(v[0]);}''', 'wasm32')
        data = describe(module)
        self.assertEqual(data['target']['pointer_bits'], 32)
        self.assertEqual(data['procedures'][0]['arguments'][0]['bytes'], 16)
        self.assertEqual(data['wires'][0]['fields'][1],
                         dict(name='_', start=32, end=64, reserved=True))
        self.assertIn('wasm32', data['supported_targets'])
        for style in ('c', 'rust'):
            with self.assertRaisesRegex(ValueError, 'guest interface'):
                interface(module, style)

    def test_pointer_qualifiers(self):
        module = compile_source(MIXED)
        c = interface(module, 'c')
        self.assertIn('uint32_t p0, const uint64_t *p1, uint32_t *p2, _Atomic uint32_t *p2tail, '
                      'uint32_t p2next, const _Atomic uint64_t *p3', c)
        rust = interface(module, 'rust')
        self.assertIn('p0: u32, p1: *const u64, p2: *mut u32, p2tail: *mut u32, '
                      'p2next: u32, p3: *const u64', rust)

    def test_zero_arguments(self):
        module = compile_source('proc f()->u32 uses[]{return 1;}')
        self.assertIn('uint32_t f(void);', interface(module, 'c'))
        self.assertIn('pub fn f() -> u32;', interface(module, 'rust'))

    def test_rust_alias_keeps_link_name(self):
        module = compile_source('proc match()->u32 uses[]{return 1;} '
                                'proc aid_match()->u32 uses[]{return 2;}')
        rust = interface(module, 'rust')
        self.assertIn('#[link_name = "match"]', rust)
        self.assertIn('fn aid_match_()', rust)
        self.assertIn('fn aid_match()', rust)

    def test_reject_c_conflict(self):
        module = compile_source('proc switch()->u32 uses[]{return 0;}')
        with self.assertRaisesRegex(ValueError, 'reserved'):
            interface(module, 'c')
        self.assertIn('@switch', module.ir)
        self.assertEqual(describe(module)['procedures'][0]['symbol'], 'switch')

    def test_cli_json_does_not_load_llvm(self):
        import os
        proc = subprocess.run([sys.executable, '-B', 'aidc.py', 'abi', 'examples/ring.aid'],
                              env=dict(os.environ, AID_LIBLLVM='/missing'), cwd=ROOT, timeout=20,
                              capture_output=True, text=True, check=True)
        self.assertEqual(json.loads(proc.stdout)['procedures'][0]['symbol'], 'post_signal')
