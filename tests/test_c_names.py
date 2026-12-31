"""C header advisory for public names. Never rewrite a symbol or its signature."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from abi import c_header_warnings, interface
from bundle import generate, link_notes
from check import compile_source
from verification.native import native_target

ROOT = Path(__file__).resolve().parents[1]
COLLISION = 'proc rewind(value:u32)->u32 uses[] {return value;}'
SAFE = COLLISION.replace('rewind', 'turn_back')


class HostedNames(unittest.TestCase):
    def test_only_external_c_identifiers(self):
        for text in [
            SAFE,
            'fn rewind(n:u32)->u32=n;proc f(n:u32)->u32 uses[]{return rewind(n);}',
            'module test {' + 'pub ' + COLLISION + '}',
            'record State {rewind:u32;} proc f(s:loan State)->u32 uses[read(s)]{return s.rewind;}',
        ]:
            self.assertEqual(list(c_header_warnings(compile_source(text))), [])
        for name in ('rewind', 'fread', 'rename', 'fprintf'):
            m = compile_source(COLLISION.replace('rewind', name))
            (warning,) = c_header_warnings(m)
            self.assertIn(name, warning)
            self.assertIn('<stdio.h>', warning)

    def test_public_signature_and_object_are_not_renamed(self):
        for t in ('aarch64', 'x86_64', 'riscv64'):
            m = compile_source(COLLISION, t)
            files, r = generate(m, COLLISION.encode(), 3, True)
            self.assertEqual(r['c_header_warnings'], list(c_header_warnings(m)))
            self.assertIn('rewind', ' '.join(link_notes(r)))
            self.assertNotIn('c_header_error', r)
            self.assertIn(b'extern uint32_t rewind(', files['module.h'])
            self.assertIn(b'@rewind(', files['raw.ll'])
            self.assertIn(b'rewind', files['module.o'])
            original = json.loads(files['abi.json'])
            self.assertEqual(original['procedures'][0]['symbol'], 'rewind')
        guest = compile_source(COLLISION, 'wasm32')
        _, report = generate(guest, COLLISION.encode(), 3, False, wasm_export=['rewind'])
        self.assertNotIn('c_header_warnings', report)
        self.assertEqual(report['wasm']['exports'][0]['name'], 'rewind')

    def test_real_c11_client_and_cli(self):
        target = native_target()
        cc = shutil.which('cc')
        self.assertIsNotNone(cc)
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            for text in (COLLISION, SAFE):
                src = folder / 'source.aid'
                src.write_text(text)

                def invoke(action, *args):
                    return subprocess.run(
                        [sys.executable, '-B', ROOT / 'aidc.py', action, src, '--target', target, *args],
                        check=True,
                        capture_output=True,
                        timeout=30,
                    )

                header = invoke('abi', '--format', 'c')
                self.assertEqual(header.stdout, interface(compile_source(text, target), 'c').encode())
                self.assertEqual(b'<stdio.h>' in header.stderr, text == COLLISION)
                for name in ('json', 'rust'):
                    self.assertFalse(invoke('abi', '--format', name).stderr)
                dest = folder / ('collision' if text == COLLISION else 'safe')
                built = invoke('build', '--closed', '-o', dest)
                self.assertEqual(b'<stdio.h>' in built.stderr, text == COLLISION)
                self.assertEqual((dest / 'module.h').read_bytes(), header.stdout)
                for stdio in (False, True):
                    user = (b'#include <stdio.h>\n' if stdio else b'') + header.stdout
                    result = subprocess.run(
                        [cc, '-x', 'c', '-std=c11', '-Werror', '-fsyntax-only', '-'],
                        input=user,
                        capture_output=True,
                        timeout=15,
                    )
                    self.assertEqual(result.returncode != 0, stdio and text == COLLISION)
                    if result.returncode:
                        self.assertIn(b'rewind', result.stderr)
