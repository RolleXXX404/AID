"""Large JSON arguments, detached invocation roots and trace-free little-endian export."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from check import compile_source
from model import _invoke, run
from run_buffer import save


ROOT = Path(__file__).resolve().parents[1]
FRAME = """proc paint(img:edit buffer<u32,82944>) -> bool uses [read(img),write(img)] {
    img[0]=0xff453423;
    img[82943]=img[1]+%17;
    return true;
}"""
SMALL = """proc change(data:edit view<u32,2>, x:u32)->u32 uses[read(data),write(data)]{
    data[1]=x;return data[0];
}"""
HELPER = """internal proc bump(data:edit buffer<u32,4096>,k:u32)->u32 uses[read(data),write(data)]{
    guard k<4096 else return 1;
    data[k]=data[k]+%1;
    return 0;
}
proc process(data:edit buffer<u32,4096>)->u32 uses[read(data),write(data)] {
    for i in 0..128 invariant [i<=128] {let p=bump(&mut data,i);}
    return data[127];
}"""
RECORDS = """record Item {value:u32;}
internal proc change(x:edit Item)->u32 uses[read(x),write(x.value)] {
    x.value=x.value+%1;return x.value;
}
internal proc pair(a:edit view<Item,2>)->u32 uses[read(a),write(a)]{
    let updated=change(&mut a[0]);return change(&mut a[1]);
}
proc step(a:edit buffer<Item,8>)->u32 uses[read(a),write(a)] {
    let middle=slice_mut(a,3,2);
    let code=pair(middle);
    drop middle;
    return change(&mut a[4]);
}"""


class BufferRun(unittest.TestCase):
    def setUp(self):
        self.dir = Path(self.enterContext(TemporaryDirectory()))
        self.src = self.dir / 'input.aid'
        self.src.write_text(SMALL, encoding='ascii')

    def cli(self, *args, data=b'', good=True):
        p = subprocess.run(
            [sys.executable, '-B', ROOT / 'aid', *args],
            capture_output=True,
            input=data,
            timeout=30,
            cwd=self.dir,
        )
        self.assertNotIn(b'Traceback', p.stderr)
        if good:
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertFalse(p.stderr)
        else:
            self.assertNotEqual(p.returncode, 0)
            self.assertFalse(p.stdout)
        return p

    def test_large_file_and_stdin_identical(self):
        raw = json.dumps([[0] * 82944], separators=(',', ':')).encode()
        self.assertGreater(len(raw), 131072)
        self.src.write_text(FRAME, encoding='ascii')
        (self.dir / 'pixels.json').write_bytes(raw)
        buf = struct.pack('<82944I', 0xFF453423, *([0] * 82942), 17)
        for i, source in enumerate(['pixels.json', '-']):
            dest = self.dir / f'img{i}.bin'
            p = self.cli(
                'run',
                self.src,
                '--proc',
                'paint',
                '--args-file',
                source,
                '--dump-buffer',
                'img',
                '-o',
                dest,
                data=raw if i else b'',
            )
            self.assertEqual(dest.read_bytes(), buf)
            self.assertEqual(
                json.loads(p.stdout),
                dict(
                    result=True,
                    buffer=dict(
                        name='img',
                        element='u32',
                        count=82944,
                        bytes=331776,
                        byte_order='little',
                        sha256=sha256(buf).hexdigest(),
                    ),
                ),
            )
            self.assertEqual((self.dir / 'pixels.json').read_bytes(), raw)

    def test_default_json_and_source_stdin(self):
        raw = '[[1,2],31]'
        (self.dir / 'args').write_text(raw, encoding='ascii')
        expected = self.cli('run', self.src, '--proc', 'change', '--args', raw).stdout
        self.assertEqual(
            self.cli('run', '-', '--proc', 'change', '--args-file', 'args', data=SMALL.encode()).stdout,
            expected,
        )
        self.assertEqual(
            self.cli('run', self.src, '--proc', 'change', '--args-file', '-', data=raw.encode()).stdout,
            expected,
        )
        self.assertEqual(json.loads(expected)['events'], [['store', 'data', 1], ['read', 'data', 0]])

    def test_invalid_input_never_clobbers_files(self):
        path = self.dir / 'args'
        path.write_bytes(b'[[1,2],7]')
        base = ['run', self.src, '--proc', 'change']
        for extra in (
            ['--args-file', '-', '--args', '[]'],
            ['--args-file', 'missing'],
            ['--args-file', 'args', '-o', 'args'],
            ['--dump-buffer', 'data'],
            ['--args-file', 'args', '--dump-buffer', 'data', '-o', 'args'],
            ['--args-file', 'args', '--dump-buffer', 'x', '-o', 'out'],
            ['--args-file', 'args', '--dump-buffer', 'missing', '-o', 'out'],
            ['--args-file', '-', '--dump-buffer', 'data', '-o', 'out'],
        ):
            self.cli(*base, *extra, data=b'[[1,true],2]', good=False)
        self.cli('run', '-', '--proc', 'change', '--args-file', '-', data=b'[]', good=False)
        self.cli('check', self.src, '--args-file', 'args', good=False)
        self.cli('run', self.src, '--proc', 'change', '--args-file', '-', data=b'\xff', good=False)
        self.assertFalse((self.dir / 'out').exists())
        self.assertEqual(path.read_bytes(), b'[[1,2],7]')
        self.assertEqual(self.src.read_text('ascii'), SMALL)

    def test_exact_formats_and_workspace(self):
        for element, values, fmt in [
            ('u64', [0, 2**64 - 1], '<2Q'),
            ('i64', [-(2**63), 2**63 - 1], '<2q'),
            ('i32', [-(2**31), -1], '<2i'),
            ('f32', [-0.0, 1.25], '<2f'),
            ('f64', [1.5, -0.0], '<2d'),
        ]:
            effects = 'fp,' if element.startswith('f') else ''
            src = f'proc keep(a:edit view<{element},2>)->u32 uses[{effects}write(a)]{{return 3;}}'
            module = compile_source(src)
            out = self.dir / element
            result = save(module, 'keep', [values], 'a', out)
            self.assertEqual(result['result'], 3)
            self.assertEqual(out.read_bytes(), struct.pack(fmt, *values))
            with self.assertRaises(FileExistsError):
                save(module, 'keep', [values], 'a', out)
        ws = compile_source(
            'workspace W {x:buffer<u32,2>;} proc test(w:edit W)->u32 uses[write(w)] {w.x[0]=9;return 0;}'
        )
        dest = self.dir / 'x'
        save(ws, 'test', [{'x': [1, 2]}], 'w.x', dest)
        self.assertEqual(dest.read_bytes(), struct.pack('<II', 9, 2))
        with self.assertRaises(ValueError):
            save(compile_source(RECORDS), 'step', [], 'a', self.dir / 'records')

    def test_nested_calls_borrow_one_private_snapshot(self):
        m = compile_source(HELPER)
        data = [0] * 4096
        with patch('model.deepcopy', wraps=deepcopy) as copy:
            full = run(m, 'process', [data])
            self.assertEqual(copy.call_count, 1)
        short = run(m, 'process', [data], collect_events=False)
        self.assertEqual(len(full.pop('events')), 257)
        self.assertEqual(full, short)
        self.assertEqual(full['objects']['data'], [1] * 128 + [0] * (4096 - 128))
        self.assertEqual(data, [0] * 4096)
        with self.assertRaises(ValueError):
            run(m, 'process', [data], store_values=True, collect_events=False)
        bad = data.copy()
        bad[-1] = -1
        for name, args in [('process', [bad]), ('bump', [bad, 0])]:
            with self.assertRaises(ValueError):
                _invoke(m, name, args)

    def test_slice_and_row_are_visible_to_later_calls_only(self):
        m = compile_source(RECORDS)
        data = [dict(value=n) for n in range(8)]
        expected = deepcopy(data)
        expected[3]['value'] += 1
        expected[4]['value'] += 2
        full = run(m, 'step', [data], store_values=True)
        self.assertEqual(full['objects']['a'], expected)
        self.assertEqual(full['result'], 6)
        self.assertEqual(
            [e for e in full.pop('events') if e[0] == 'store'],
            [['store', 'a', 3, 'value', 4], ['store', 'a', 4, 'value', 5], ['store', 'a', 4, 'value', 6]],
        )
        self.assertEqual(full, run(m, 'step', [data], collect_events=False))
        self.assertEqual(data[4]['value'], 4)
        with self.assertRaisesRegex(ValueError, 'aliases'):
            run(m, 'step', [[data[0]] * 8], collect_events=False)
