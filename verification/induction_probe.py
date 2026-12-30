"""Compare explicitly listed positions with one arbitrary input before introducing proof-only binding."""

import subprocess
from time import perf_counter

from check import compile_with_proofs
from objectinfo import require
from syntax import AidError
from verification.frontend import RUST


def copy(n, probe, wrong=False):
    signature = ',j:u32' if probe else ''

    def claims(bound):
        keys = ['j'] if probe else map(str, range(n))
        return ','.join(f'{key}<{bound}=>dst[{key}]==src[{key}]' for key in keys)

    value = 'src[0]' if wrong else 'src[i]'
    return f"""proc copy(src:loan buffer<u32,{n}>,dst:edit buffer<u32,{n}>,count:u32{signature})->u32
      uses[read(src),read(dst),write(dst)] ensures [{claims('result')}] {{
       guard count<={n} else return 0;
       for i in 0..count limit {n} invariant [i<=count,{claims('i')}] {{dst[i]={value};}}
       return count;
    }}"""


def main():
    for n in [1, 4, 16, 32, 65536]:
        for probe in [True, False] if n < 100 else [True]:
            source = copy(n, probe)
            start = perf_counter()
            _, (p,) = compile_with_proofs(source)
            t1 = perf_counter()
            rs = subprocess.check_output(
                [RUST, 'prove', '-', '--proc', 'copy', '--format', 'smt2'],
                input=source.encode(),
                timeout=90,
            )
            t2 = perf_counter()
            require(p.conditions == rs.count(b'(check-sat'), 'mismatched obligation count')
            print(
                n,
                'probe' if probe else 'enumerated',
                'claims',
                p.conditions,
                'Python',
                len(p.query),
                'Rust',
                len(rs),
                'bytes, single end-to-end including Rust process %.2f / %.2f ms'
                % ((t1 - start) * 1e3, (t2 - t1) * 1e3),
            )
            if n == 1:
                continue
            broken = copy(n, probe, True)
            try:
                compile_with_proofs(broken)
            except AidError as ex:
                require(ex.code == 'E88', str(ex))
            else:
                raise ValueError('missed source mutation')
            rs = subprocess.run(
                [RUST, 'check', '-'], capture_output=True, input=broken.encode(), timeout=90
            )
            require(rs.returncode == 1 and b'E88' in rs.stderr, 'missing Rust rejection')
            print('PASS both E88 substitution src[0] for src[i]')


if __name__ == '__main__':
    main()
