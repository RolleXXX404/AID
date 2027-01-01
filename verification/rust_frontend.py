#!/usr/bin/env python3
"""Compare the two independent AID front ends, including failure locations."""
from collections import Counter
import io
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / 'tests')]

from check import compile_source
from syntax import AidError, lex
from verification import compat, protocol

from verification.frontend import OUT, RUST


def cargo(command, *args):
    subprocess.run(['cargo', command, '--locked', '--offline', '--target-dir', OUT, *args],
                   cwd=ROOT, timeout=300, check=True)


def token_changes(source, replacements, *, keep_identity=False):
    starts = [0] + [i+1 for i,c in enumerate(source) if c=='\n']
    for tok in lex(source):
        if tok.s == '<eof>':
            break
        pos = starts[tok.line-1] + tok.col-1
        for replacement in replacements:
            if keep_identity or tok.s != replacement:
                yield source[:pos] + replacement + source[pos+len(tok.s):]


def extra_cases():
    from verification.fusion import specimen
    from test_left_shift import cases as shift_cases
    # Keep the grammar comparison separate from the procedure/slot oracles.
    for path in sorted((ROOT / 'examples').rglob('*.aid')):
        # This corpus also runs in --portable, without a solver. The full
        # profile compares proof obligations in verification/postconditions.py.
        # Numerical examples carry proofs replayed in system_contracts.py.
        if path.parent.name in ('contracts','systems','modules','arithmetic'):
            continue
        source = path.read_text(encoding='utf-8')
        yield from token_changes(source, ('', '0', '@'), keep_identity=True)
    for fields in ('', 'a:0..32;', 'a:0..0;', 'a:0..33;', 'a:0..31;',
                   '_:0..31; a:30..32;', 'a:0..1; a:1..32;', 'pack:0..32;',
                   'a:0..8; _:8..16; b:16..32;', '_:0..32;'):
        for value in ('W.a(x)', 'W.pack()', 'W.pack(a=x)', 'W.pack(a=1,a=0)',
                      'W.pack(a=256,b=0)', 'W.pack(a=1,b=2)', 'W._(x)'):
            yield f'wire W:u32 {{{fields}}} proc f(x:u32)->u32 uses[]{{return {value};}}'
    for w in (32, 64):
        for text, _ in shift_cases(w):
            yield text
        for power in range(w):
            probe = specimen(w, power)
            yield probe
            yield probe.replace('return 0;', 'return 9;', 1)
            yield probe.replace('entries - 1', 'entries -% 1')
            yield probe.replace('entries &', 'second &').replace(
                f'(entries:u{w})', f'(entries:u{w}, second:u{w})')
        for size in (1, 2, 8, 63, 64):
            header = f'proc f(q:slot<u{w},{size}>, x:u{w})->u32 uses[publish(q) on 9]{{'
            stages = ''.join(f'stage q[{i}]=x;' for i in reversed(range(size)))
            for end in ('publish q->9;', 'cancel q->0;', 'stage q[0]=x; cancel q->0;'):
                yield header + stages + end + '}'
        for op in ('add', 'sub', 'mul'):
            yield (f'proc f(q:slot<u{w},1>, x:u{w})->u{w} uses[publish(q) on 0]{{'
                   f'let y={op}_checked(2,x) else {{cancel q->1;}}'
                   'stage q[0]=y;publish q->0;}')
    for literal in ('0x_1', '123__4', '0x', '2_', '9' * 67, '0' * 65, '0xffff_ffff_ffff_ffff'):
        yield f'// UTF-8 проверка\nproc f()->u64 uses[]{{return {literal};}}'


class Corpus:
    def __init__(self):
        self.payload = bytearray()
        self.boundaries = [0]
        self.cases = []
        self.codes = Counter()

    def record(self, source, target='aarch64'):
        data = source.encode('utf-8')
        self.payload.extend(f'{target} {len(data)}\n'.encode() + data)
        self.boundaries.append(len(self.payload))
        try:
            module = compile_source(source, target)
        except AidError as ex:
            code = f'{ex.code} {ex.token.line} {ex.token.col}'
            self.codes[ex.code] += 1
            self.cases.append((target, source, code, b''))
            raise
        self.codes['OK'] += 1
        self.cases.append((target, source, 'OK', module.ir.encode('utf-8')))
        return module

    def add(self, source, target='aarch64'):
        try:
            self.record(source, target)
        except AidError:
            pass

    def _batches(self, batch_size):
        # Partition complete input frames before launching the first child.
        if batch_size is not None and (type(batch_size) is not int or batch_size < 1):
            raise ValueError('invalid Rust comparison batch size')
        count = len(self.cases)
        if (not count or len(self.boundaries) != count + 1 or self.boundaries[0] != 0
                or self.boundaries[-1] != len(self.payload)
                or any(a >= b for a, b in zip(self.boundaries, self.boundaries[1:]))):
            raise ValueError('incomplete Rust comparison corpus')
        size = batch_size or count
        for start in range(0, count, size):
            end = min(count, start + size)
            payload = self.payload if size >= count else self.payload[self.boundaries[start]:self.boundaries[end]]
            yield start, end, payload

    @staticmethod
    def _run(binary, payload, group_size):
        opts = ['--group-claims', str(group_size)] if group_size != 1 else []
        return subprocess.run([binary, *opts], input=payload, stdout=subprocess.PIPE,
                              cwd=ROOT, check=True, timeout=180).stdout

    def _verify_batch(self, output, start, end, accepted=None):
        stream = io.BytesIO(output)
        for idx in range(start, end):
            target, source, status, expected = self.cases[idx]
            line = stream.readline()
            if not line.endswith(b'\n'):
                raise ValueError(f'missing or truncated Rust reply at case {idx+1}')
            header = line[:-1].decode('ascii')
            actual = b''
            if header.startswith('OK '):
                if status != 'OK' or header != f'OK {len(expected)}':
                    raise ValueError(f'case {idx+1} {target}: Python {status} ({len(expected)} bytes), Rust {header}')
                actual = stream.read(len(expected))
                header = 'OK'
            if (header, actual) != (status, expected):
                raise ValueError(f'case {idx+1} {target}: Python {status}, Rust {header}\n{source}\n'
                                 f'first 400 IR bytes: {expected[:400]!r} vs {actual[:400]!r}')
            if accepted is not None and header == 'OK':
                accepted.append(actual.decode('utf-8'))
        if stream.read():
            raise ValueError(f'extra Rust corpus output after case {end}')

    def _passed(self, binary):
        print(f'PASS {binary.parent.parent.name}: {len(self.cases)} cases, '
              f'{self.codes["OK"]} identical IR, {len(self.cases) - self.codes["OK"]} '
              f'identical codes and positions ({len(self.codes.keys() - {"OK"})} error codes)', flush=True)

    def compare(self, binary, *, keep_ir=False, group_size=1, batch_size=None):
        accepted = []
        count = len(self.cases)
        for start, end, payload in self._batches(batch_size):
            result = self._run(binary, payload, group_size)
            self._verify_batch(result, start, end, accepted if keep_ir else None)
            if end - start < count:
                print(f'Checked {binary.parent.parent.name} cases {start+1}..{end} of {count}', flush=True)
        self._passed(binary)
        return accepted

    def compare_pair(self, debug, release, *, batch_size=256):
        """Check one complete batch in both profiles before starting the next.

        Children keep their own time limits. Only this thread reads replies,
        emits progress and certifies the pair. A failure is never retried.
        """
        from concurrent.futures import ThreadPoolExecutor

        if debug == release:
            raise ValueError('expected two distinct Rust comparison profiles')
        profiles = (debug, release)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for start, end, payload in self._batches(batch_size):
                jobs = [pool.submit(self._run, binary, payload, 1) for binary in profiles]
                for binary, job in zip(profiles, jobs, strict=True):
                    result = job.result()
                    try:
                        self._verify_batch(result, start, end)
                    except ValueError as exc:
                        raise ValueError(f'{binary.parent.parent.name}: {exc}') from exc
                print(f'Checked debug and release cases {start+1}..{end} of {len(self.cases)}', flush=True)
        for binary in profiles:
            self._passed(binary)


def main():
    cargo('test')
    cargo('build', '--example', 'check_corpus')
    cargo('build', '--release', '--bin', 'aidc-rs', '--example', 'check_corpus')
    corpus = Corpus()
    for _, target, source, _ in compat.corpus():
        corpus.add(source, target)
    protocol.check(corpus.record)
    protocol.check_branches(corpus.record)
    protocol.check_joins(corpus.record)
    protocol.check_receipts(corpus.record)
    protocol.check_multiple(corpus.record)
    for source in extra_cases():
        corpus.add(source)
    for profile in ('debug', 'release'):
        corpus.compare(OUT / profile / 'examples/check_corpus')
    with tempfile.TemporaryDirectory(prefix='aid-rust-') as tmp:
        ir = Path(tmp) / 'ipc.ll'
        subprocess.run([RUST, 'raw', ROOT / 'examples/ipc.aid', '-o', ir],
                       cwd=tmp, check=True, timeout=30)
        if ir.read_bytes() != (ROOT / 'verification/ipc.ll').read_bytes():
            raise ValueError('Rust CLI changed the frozen IPC module')
        print('PASS Rust CLI: frozen IPC IR')


if __name__ == '__main__':
    main()
