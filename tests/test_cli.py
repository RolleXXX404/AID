"""Public CLI and diagnostic regression tests. No LLVM library required."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from check import compile_source
from diagnostics import diagnostic
from syntax import AidError

ROOT = Path(__file__).resolve().parents[1]
EDGE = '''proc get(a: view<u64,8>, i:u64) -> u64 uses [read(a)] {
    guard i <= 8 else {return 1;}
    return a[i];
}
'''


def invoke(*args):
    return subprocess.run([sys.executable, '-B', ROOT / 'aidc.py', *args], cwd=ROOT,
                          capture_output=True, text=True, timeout=20)


class DiagnosticTests(unittest.TestCase):
    def test_boolean_expectations_name_the_source_type(self):
        prefix = 'proc f(x:u32)->bool uses[]{return '
        for src, code, message, hint in (
            (prefix+'x;}', 'E12', 'expected bool, got u32', 'compare'),
            (prefix+'1;}', 'E10', 'expected bool, got an integer literal', 'true or false'),
            (prefix.replace('x:u32','x:i64')+'x;}', 'E55', 'expected bool, got i64', 'compare'),
            ('proc f(x:bool)->u32 uses[]{return x;}', 'E12', 'expected u32, got bool', 'when (flag)'),
        ):
            data = self.diagnose(src)
            self.assertEqual((data['code'],data['message']),(code,message))
            self.assertIn(hint,data['help'])
        for present,missing in [('true','false'),('false','true')]:
            src = f'proc f(x:bool)->u32 uses[]{{return when(x){{{present}->3;}};}}'
            self.assertEqual(self.diagnose(src)['message'], f'non-exhaustive when, add else or cover {missing}')

    def diagnose(self, src):
        with self.assertRaises(AidError) as err:
            compile_source(src)
        return json.loads(diagnostic('test.aid', src, err.exception, 'json'))

    def test_false_branch_and_reversed_comparison(self):
        src = EDGE.replace('i <= 8 else {return 1;}', '8 < i else {return a[i];}').replace(
            '    return a[i];', '    return 0;')
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E24')
        self.assertIn('0..7', data['message'])
        self.assertIn('false branch gives i <= 8', data['notes'][0]['message'])

    def test_path_does_not_include_sibling(self):
        src = '''proc f(x:u32)->u32 uses[] {
            if x == 0 {guard x != 1 else {return 1;} return 0;}
            else {return x + 1;}
        }'''
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E16')
        self.assertIn('2..4294967296', data['message'])
        self.assertEqual(len(data['notes']), 1)
        self.assertIn('x != 0', data['notes'][0]['message'])

    def test_wrapping_loses_bound(self):
        src = '''proc f(x:u32)->u32 uses[] {
            guard x < 10 else {return 0;}
            let n = x +% 1;
            return 1 << n;
        }'''
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E15')
        self.assertIn('0..31', data['message'])
        self.assertIn('0..4294967295', data['message'])
        self.assertEqual([x['line'] for x in data['notes']], [2, 3])
        self.assertIn('+%', data['notes'][1]['message'])

    def test_overflow_path(self):
        src = '''proc f(q:slot<u32,1>, x:u32)->u32 uses[publish(q) on 0] {
            let n=add_checked(x,1) else {return 1;}
            cancel q -> 2;
        }'''
        data = self.diagnose(src)
        self.assertEqual(data['code'], 'E30')
        self.assertIn('overflow branch', data['notes'][0]['message'])

    def test_already_staged(self):
        src = '''proc f(q:slot<u32,1>)->u32 uses[publish(q) on 0] {
            stage q[0]=0;
            stage q[0]=1;
            publish q -> 0;
        }'''
        data = self.diagnose(src)
        self.assertEqual((data['code'], data['line'], data['notes'][0]['line']), ('E35', 3, 2))

    def test_missing_token_at_eof(self):
        data = self.diagnose('proc f() -> u32 uses [] {\n')
        self.assertEqual((data['code'], data['line'], data['column'], data['end_column']),
                         ('E02', 2, 1, 1))

    def test_incomplete_block_after_let_points_to_opening_statement(self):
        data = self.diagnose('proc f(x:u32)->u32 uses [] {\n'
                             '  if x < 42 {\n    let y = x;\n  } else { return 0; }\n}')
        self.assertEqual((data['code'], data['line'], data['column']), ('E36', 2, 3))
        self.assertIn('x < 42', data['notes'][0]['message'])

    def test_text_source_and_caret(self):
        src = EDGE.replace('    ', '\t')
        with self.assertRaises(AidError) as err:
            compile_source(src)
        message = diagnostic('edge.aid', src, err.exception)
        lines = message.splitlines()
        self.assertTrue(lines[0].startswith('edge.aid:3:9: E24:'))
        self.assertEqual(lines[1].index('a['), lines[2].index('^'))
        self.assertEqual(lines[4].index('<='), lines[5].index('^^'))


class CliTests(unittest.TestCase):
    def test_pipe_source_to_inspection_and_execution(self):
        data = b'proc f(x:bool)->bool uses[]{return !x;}\r\n'
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)/'input.aid'
            path.write_bytes(data)
            for action,options in (('raw',[]), ('flow',[]), ('abi',[]),
                                   ('run',['--proc','f','--args','[false]'])):
                def call(name):
                    return subprocess.run(
                        [sys.executable,'-B',ROOT/'aid',action,name,*options],
                        input=data,cwd=work,capture_output=True,check=True,timeout=30,
                    ).stdout
                self.assertEqual(call('-'),call(path))

    def test_redirected_source_has_the_same_protection_as_a_named_input(self):
        with tempfile.TemporaryDirectory() as work:
            source=Path(work)/'flags.aid'
            data=b'proc f(x:bool)->bool uses[]{return !x;}'
            source.write_bytes(data)
            aliases=[source]
            if hasattr(os,'link'):
                other=Path(work)/'mirror.aid'
                other.hardlink_to(source)
                aliases.append(other)
            for output in aliases:
                with source.open('rb') as stream:
                    result = subprocess.run(
                        [sys.executable,'-B',ROOT/'aid','raw','-','-o',output],
                        cwd=work,stdin=stream,capture_output=True,timeout=30,
                    )
                self.assertEqual(result.returncode,2)
                self.assertIn(b'overwrite',result.stderr)
                self.assertEqual(source.read_bytes(),data)

    def test_package_version_without_toolchain_or_input(self):
        import tomllib

        version = tomllib.loads((ROOT / 'Cargo.toml').read_text(encoding='utf-8'))['package']['version']
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder / 'Cargo.toml').write_text('[package]\nversion = "9.9.9"\n')
            for name in ('aid', 'aidc.py'):
                for flag in ('-V', '--version'):
                    result = subprocess.run(
                        [sys.executable, '-B', ROOT / name, flag],
                        cwd=folder, stdin=subprocess.DEVNULL, capture_output=True, timeout=30,
                        env=dict(os.environ, PATH='', AID_LIBLLVM=str(folder / 'no-llvm')),
                    )
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, f'{name} {version}\n'.encode())
                    self.assertFalse(result.stderr)
        self.assertIn('--version', invoke('--help').stdout)
        for args in (['check', 'verification/broken.aid', '--version'], ['-V', 'check', '-']):
            self.assertNotEqual(invoke(*args).returncode, 0)

    def test_no_output_clobber_on_error(self):
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / 'out'
            out.write_text('keep')
            result = invoke('raw', 'verification/broken.aid', '-o', out, '--diagnostic-format=json')
            self.assertEqual(result.returncode, 1)
            self.assertEqual(result.stdout, '')
            self.assertEqual(json.loads(result.stderr)['code'], 'E32')
            self.assertEqual(out.read_text(), 'keep')

    def test_reject_source_alias(self):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / 'source.aid'
            other = Path(work) / 'output'
            src.write_text('proc f()->u32 uses[] {return 0;}')
            aliases = [src]
            if hasattr(os, 'link'):
                other.hardlink_to(src)
                aliases.append(other)
            if hasattr(os, 'symlink') and os.name == 'posix':
                symbolic = Path(work) / 'symbolic'
                symbolic.symlink_to(src)
                aliases.append(symbolic)
            for output in aliases:
                with self.subTest(path=output.name):
                    result = invoke('raw', src, '-o', output)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn('overwrite', result.stderr)
                    self.assertEqual(src.read_text(), 'proc f()->u32 uses[] {return 0;}')

    def test_flow_filter(self):
        result = invoke('flow', 'examples/ring.aid', '--proc', 'post_signal')
        self.assertEqual(result.returncode, 0)
        self.assertIn('cancel q -> 1:u32', result.stdout)
        self.assertIn('publish q -> 0:u32', result.stdout)
        self.assertNotIn('ring_bytes', result.stdout)
        self.assertNotIn('store atomic', result.stdout)

    def test_json_is_for_errors(self):
        result = invoke('run', 'examples/ipc.aid', '--proc', 'ipc_extra',
                        '--args', '[4290772992]', '--diagnostic-format=json')
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stderr, '')
        self.assertEqual(json.loads(result.stdout)['result'], 256)


class ProtocolDiagnosticTests(unittest.TestCase):
    def diagnose(self, source, code):
        with self.assertRaises(AidError) as err:
            compile_source(source)
        item = json.loads(diagnostic('файл"1.aid', source, err.exception, 'json'))
        self.assertEqual(item['code'],code)
        self.assertTrue(item['help'])
        return item

    def test_exact_spelling_span_and_unique_edit(self):
        template = 'record X{count:u32;}\nproc f(v:X)->u32 uses[read(v)]{\n\treturn v.NAME;\n}'
        for name in ('Count','coutn','countt','coun','cout'):
            with self.subTest(name=name):
                err = self.diagnose(template.replace('NAME',name),'E51')
                self.assertEqual((err['line'],err['column'],err['end_column']),(3,11,11+len(name)))
                self.assertEqual(err['replacement'],'count')
                self.assertEqual(err['notes'][0]['line'],1)
        for src in (template.replace('NAME','missing'), template.replace('count:u32;', 'count:u32;counts:u32;').replace('NAME','countx')):
            self.assertNotIn('replacement',self.diagnose(src,'E51'))

    def test_variants_and_nominal_type_notes(self):
        header = 'error S:u32{Good=0;Bad=1;}\nenum X:u32{A=0;}\nproc f()->S uses[]{return '
        self.assertEqual(self.diagnose(header+'S.Godo;}','E52')['replacement'],'Good')
        wrong = self.diagnose(header+'X.A;}','E55')
        self.assertTrue({1,2} <= {x['line'] for x in wrong['notes']})
        self.assertIn('expected S, got X',wrong['message'])

    def test_named_fields_and_order_positions(self):
        code = (ROOT / 'examples/protocol/dispatch.aid').read_text(encoding='ascii')
        err = self.diagnose(code.replace('stage dst.flags = FLAG;',''),'E37')
        self.assertIn('flags',err['message'])
        self.assertTrue(any('dst.flags' in n['message'] for n in err['notes']))
        err = self.diagnose(code.replace('src.value','src.tag'),'E38')
        self.assertIn('value',err['message'])
        err = self.diagnose(code.replace('publish dst, consume src','consume src, publish dst'),'E61')
        self.assertEqual([x['message'] for x in err['notes'][-2:]],['position 1: dst','position 2: src'])
        err = self.diagnose(code.replace('-> Status.Ok;', '-> Status.Overflow;'),'E31')
        self.assertIn('Status.Ok',err['message'])

    def test_help_catalog_and_public_command(self):
        import re
        from diagnostics import HELP
        files = [*ROOT.glob('*.py'), *(ROOT/'rust').rglob('*.rs')]
        used = {c for path in files for c in re.findall(r"""['"](E\d\d)['"]""",path.read_text(encoding='utf-8'))}
        self.assertEqual(set(HELP),used)
        self.assertEqual(invoke('explain','E72').stdout,'E72 '+HELP['E72']+'\n')
        self.assertEqual(invoke('explain','E99').stdout,'E99 '+HELP['E99']+'\n')
        self.assertEqual(invoke('explain','E00').returncode,2)


class CollectDiagnosticTests(unittest.TestCase):
    BAD = '''proc a(q:slot<u32,2>)->u32 uses[publish(q) on 0] {
    stage q[0]=42;
    publish q -> 0;
}
proc good(x:u32)->u32 uses[] {return x;}
proc underflow()->u32 uses[] {return 1 - 2;}
proc a()->u32 uses[] {return 0;}
'''

    def test_collection_does_not_create_partial_module(self):
        from check import ModuleErrors
        with self.assertRaises(ModuleErrors) as group:
            compile_source(self.BAD, keep_going=True)
        self.assertEqual([(e.code,e.token.line) for e in group.exception.errors],
                         [('E32',3),('E16',6),('E11',7)])
        self.assertEqual(group.exception.errors[-1].notes[0].token.line,1)
        with self.assertRaises(AidError) as err:
            compile_source(self.BAD)
        self.assertEqual(err.exception.code,'E32')
        with self.assertRaisesRegex(ValueError,'keep_going'):
            compile_source(self.BAD,keep_going=1)

    def test_json_is_always_a_list_and_the_previous_output_survives(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work)/'many.aid'
            out = Path(work)/'names'
            out.write_text('keep')
            for source, expected in [(self.BAD,['E32','E16','E11']),
                                     ('@',['E01']),('proc f() -> u32 uses[]{',['E02'])]:
                path.write_text(source)
                result = invoke('check',path,'--keep-going','--diagnostic-format=json','-o',out)
                self.assertEqual((result.returncode,result.stdout),(1,''))
                self.assertEqual([x['code'] for x in json.loads(result.stderr)],expected)
                self.assertEqual(out.read_text(),'keep')
            path.write_text(self.BAD)
            result = invoke('check',path,'--keep-going')
            self.assertTrue(result.stderr.index('E32') < result.stderr.index('E16') < result.stderr.index('E11'))
            self.assertEqual(invoke('raw',path,'--keep-going').returncode,2)
            path.write_text('proc a()->u32 uses[]{return 0;} proc b()->u32 uses[]{return 1;}')
            self.assertEqual(invoke('check',path,'--keep-going').stdout,'OK: a, b\n')

    def test_deep_input_has_a_structured_diagnostic(self):
        depth=sys.getrecursionlimit()+100
        source='proc f()->u32 uses[]{return '+ '('*depth + '1' + ')'*depth + ';}'
        with self.assertRaises(AidError) as err:
            compile_source(source)
        self.assertEqual(err.exception.code,'E90')
