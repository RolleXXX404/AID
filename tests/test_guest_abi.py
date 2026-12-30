"""Target C declarations and checks against an exported logical interface."""

import json
from pathlib import Path
import subprocess
import sys
import unittest
from tempfile import TemporaryDirectory

from abi import describe, interface
from abi_peer import compare
from check import compile_source

ROOT = Path(__file__).resolve().parents[1]


class GuestTests(unittest.TestCase):
    def test_guest_target_header_and_logical_comparison(self):
        source = """record R layout(size=16,align=8){val:u64 at 0; flag:u32 at 8;}
            proc f(a:edit R, b:loan view<u32,2>, x:u32)->u32 uses[write(a),read(b)] {
                a.val=0; a.flag=b[1]; return x;
            }"""
        modules = {t: compile_source(source, t) for t in ('aarch64', 'riscv64', 'x86_64', 'wasm32')}
        for target, module in modules.items():
            header = interface(module, 'target-c')
            self.assertIn('extern uint32_t f(Aid_R *p0, const uint32_t *p1, uint32_t p2);', header)
            if target == 'wasm32':
                self.assertIn('__wasm32__', header)
                self.assertIn('sizeof(void *) == 4', header)
                self.assertNotIn('sizeof(void *) == 8', header)
            else:
                self.assertEqual(header, interface(module, 'c'))
            for other in modules.values():
                compare(module, interface(other))
        guest = modules['wasm32']
        for change in (
            'width',
            'pointer',
            'count',
            'mode',
            'alignment',
            'extension',
            'record',
            'result',
            'symbol',
            'effects',
            'repeat',
            'bool',
            'target',
            'arguments',
        ):
            data = describe(modules['riscv64'])
            p = data['procedures'][0]
            args = p['arguments']
            if change == 'width':
                data['target']['pointer_bits'] = 32
            elif change == 'pointer':
                args[1]['writable'] = True
            elif change == 'count':
                args[1]['count'] = 4
            elif change == 'mode':
                p['parameters'][0]['access'] = 'loan'
            elif change == 'alignment':
                args[0]['alignment'] = 4
            elif change == 'extension':
                args[2]['extension'] = None
            elif change == 'record':
                data['records'][0]['fields'][1]['offset'] = 12
            elif change == 'result':
                p['result']['type'] = 'u64'
            elif change == 'symbol':
                p['symbol'] = 'unused'
            elif change == 'effects':
                p['effects'].pop()
            elif change == 'repeat':
                data['procedures'].append(p)
            elif change == 'bool':
                args[0]['count'] = True
            elif change == 'arguments':
                args.reverse()
            else:
                data['target']['name'] = 'madeup'
            with self.subTest(change=change), self.assertRaises(ValueError):
                compare(guest, json.dumps(data))
        for invalid in ('{}', 'null', '{"target":{},"target":{}}', '[]'):
            with self.assertRaises(ValueError):
                compare(guest, invalid)

    def test_interface_comparison_ignores_local_layout_of_code(self):
        raw = 'proc f(a:edit view<u32,2>)->u32 uses[write(a)]{for i in 0..2{a[i]=0;}return 0;}'
        reference = interface(compile_source(raw))
        compare(compile_source(raw.replace('for', '\n\nfor'), 'wasm32'), reference)
        compare(compile_source(raw.replace('a[i]=0', 'a[i]=1'), 'wasm32'), reference)

    def test_cli_comparison_precedes_any_output(self):
        with TemporaryDirectory() as work:
            folder = Path(work)
            src = folder / 'checked.aid'
            src.write_text(
                'proc read_at(v:view<u64,2>, x:u32)->u64 uses[read(v)] {return v[1];}', encoding='ascii'
            )
            old = folder / 'native.json'
            out = folder / 'guest.h'
            cmd = [sys.executable, '-B', ROOT / 'aidc.py', 'abi', src]
            subprocess.run(
                [*cmd, '--target', 'riscv64', '-o', old], check=True, capture_output=True, timeout=60
            )
            flags = ['--target', 'wasm32', '--format', 'target-c', '--compare-abi', old, '-o', out]
            subprocess.run([*cmd, *flags], check=True, capture_output=True, timeout=60)
            self.assertIn('const uint64_t *p0, uint32_t p1', out.read_text())
            original = old.read_bytes()
            same = subprocess.run([*cmd, *flags[:-1], old], capture_output=True, timeout=60)
            self.assertEqual(same.returncode, 2)
            self.assertEqual(old.read_bytes(), original)
            out.write_text('original')
            data = json.loads(old.read_text())
            data['procedures'][0]['arguments'][0]['bytes'] = 32
            old.write_text(json.dumps(data))
            result = subprocess.run([*cmd, *flags], capture_output=True, timeout=60)
            self.assertEqual((result.returncode, result.stdout), (1, b''))
            self.assertIn(b'logical ABI mismatch in read_at', result.stderr)
            self.assertEqual(out.read_text(), 'original')
            for invalid in (['raw', src, '--compare-abi', old], ['prove', src, '--format', 'target-c']):
                error = subprocess.run(
                    [sys.executable, '-B', ROOT / 'aidc.py', *invalid], capture_output=True, timeout=60
                )
                self.assertEqual(error.returncode, 2)

    def test_effects_and_ownership_are_interface_changes(self):
        original = 'proc f(a:loan view<u32,2>)->u32 uses[read(a)]{return a[1];}'
        peer = interface(compile_source(original))
        for changed in (
            original.replace('loan', 'edit'),
            original.replace('loan', 'own').replace('return a[1];', 'let y=a[1]; drop a; return y;'),
            original.replace('view<u32,2>', 'view<u32,3>'),
            original.replace('[read(a)]', '[]').replace('a[1]', '0'),
        ):
            module = compile_source(changed, 'wasm32')
            with self.assertRaisesRegex(ValueError, 'mismatch'):
                compare(module, peer)
