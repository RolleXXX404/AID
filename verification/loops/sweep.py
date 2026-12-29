"""Differential execution around group boundaries, including multiple loop-carried values."""

from hashlib import sha256
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from aidllvm import SIMD_DEFAULTS, SIMD_FEATURES, emit_bundle
from check import compile_source
from loopir import POLICIES
from model import run
from objectinfo import require
from verification.frontend import checked_ir
from verification.native import native_target
from verification.vector.sweep import execute

BOUNDS = (2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65)
MAX = 2**64 - 1


def program():
    names = []
    chunks = []
    for n in BOUNDS:
        for kind in ('fixed', 'dynamic', 'retry'):
            name = f'case_{kind}_{n}'
            names.append((name, n))
            body = """let saved=x;
                x=y;
                y=saved;
                if (IDX & 1)==0 {total+%=x ^ IDX;} else {total^=y +% IDX;}
                if IDX==stop {return total ^ x;}
            """
            if kind == 'retry':
                body = body.replace('IDX', 'counter')
                steps = f'do limit {n} {{ {body} counter+=1; }} when counter<n exhausted return x ^ total;'
            else:
                body = body.replace('IDX', 'i')
                end = f'n limit {n + 1}' if kind == 'dynamic' else str(n + 1)
                failure = 'else return 777;' if kind == 'dynamic' else ''
                steps = f'for i in 1..{end} {{ {body} }} {failure}'
            chunks.append(f"""proc {name}(seed:u64,n:u64,stop:u64)->u64 uses[]{{
                let mut x=seed; let mut y=n; let mut total:u64=0; let mut counter:u64=0;
                {steps}
                return total ^ y;
            }}""")
    return '\n'.join(chunks), names


def args(n):
    for bound in (0, 1, 2, n - 1, n, n + 1, n + 2, MAX):
        seed = MAX if bound % 2 else 123456789
        for stop in (0, 1, 2, n // 2, n - 1, n, n + 1, MAX):
            yield seed, bound, stop


def driver(module, names):
    count = 0
    headers = ['#include <stdint.h>', 'struct Row { uint64_t x,n,s,expected; };']
    checks = ['int test_cases(void){']
    for number, (name, n) in enumerate(names, 1):
        headers.extend(
            [
                f'extern uint64_t {name}(uint64_t,uint64_t,uint64_t);',
                f'static const struct Row rows{number}[]={{',
            ]
        )
        rows = 0
        for values in args(n):
            result = run(module, name, list(values))['result']
            headers.append('{' + ','.join(f'{v}ULL' for v in (*values, result)) + '},')
            count += 1
            rows += 1
        headers.append('};')
        checks.append(
            f'for(unsigned i=0;i<{rows};++i){{ const struct Row *r=rows{number}+i; '
            f'if({name}(r->x,r->n,r->s)!=r->expected)return {number}; }}'
        )
    checks.extend(['return 0;}', '#ifndef __wasm__', 'int main(void){return test_cases();}', '#endif'])
    return '\n'.join(headers + checks) + '\n', count


def main():
    cc = shutil.which('clang-19') or shutil.which('clang')
    host = native_target()
    require(cc, 'Clang required')
    text, names = program()
    oracle, rows = driver(compile_source(text), names)
    print(
        f'{len(names)} functions, {rows} interpreter rows, source={sha256(text.encode()).hexdigest()}',
        flush=True,
    )
    total = 0
    with TemporaryDirectory(prefix='aid-loop-cases-') as tmp:
        folder = Path(tmp)
        (folder / 'sweep.c').write_text(oracle, encoding='ascii')
        for profile, (target, _) in SIMD_FEATURES.items():
            module = compile_source(text, target, loops='keep')
            for mode in POLICIES:
                ir = checked_ir(text, module, True, simd=profile, loops=mode)
                artifacts = emit_bundle(ir, target, 2, simd=profile)
                (folder / 'folds.o').write_bytes(artifacts['obj'])
                native = target == host and profile == SIMD_DEFAULTS[host]
                runs = execute(folder, cc, target, profile, native)
                total += runs * rows
                print(f'PASS {profile} O2 {mode}, executions={runs}, raw={len(ir)} bytes', flush=True)
    print(f'PASS {total} machine results match interpreter')
    print('exit 0')


if __name__ == '__main__':
    main()
