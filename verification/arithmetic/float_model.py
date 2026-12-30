"""Independent native rounding checks for the binary32 and binary64 model."""

import ctypes as C
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

import floatmath as fp
from objectinfo import require

SOURCE = r"""
#include <stdint.h>
#include <float.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53, "IEEE required");

#define REF(W, FP, WORD, ROOT, PARSE) \
WORD calc##W(int op, WORD a, WORD b) { \
    FP x, y, z; WORD raw; \
    memcpy(&x,&a,sizeof x); memcpy(&y,&b,sizeof y); \
    switch(op) { \
        case 0: z=x+y; break; case 1: z=x-y; break; \
        case 2: z=x*y; break; case 3: z=x/y; break; \
        default: z=ROOT(x); break; \
    } \
    memcpy(&raw,&z,sizeof raw); return raw; \
} \
WORD parse##W(const char *text) { \
    FP z=PARSE(text,NULL); WORD raw; \
    memcpy(&raw,&z,sizeof raw); return raw; \
}
REF(32,float,uint32_t,sqrtf,strtof)
REF(64,double,uint64_t,sqrt,strtod)
"""


def check(lib, w):
    word = C.c_uint32 if w == 32 else C.c_uint64
    step = getattr(lib, f'calc{w}')
    step.restype, step.argtypes = word, [C.c_int, word, word]
    parse = getattr(lib, f'parse{w}')
    parse.restype, parse.argtypes = word, [C.c_char_p]
    frac, _ = fp.layout(w)
    neg = 1 << (w - 1)
    inf = fp.infinity(w)
    pos = (
        0,
        1,
        2,
        (1 << frac) - 1,
        1 << frac,
        (1 << frac) + 1,
        fp.pack(1, w),
        fp.pack(3, w),
        inf - 2,
        inf - 1,
        inf,
        inf + 1,
        fp.nan(w),
    )
    values = [x | s for x in pos for s in (0, neg)]
    rng = Random(718 * w)
    pairs = [(x, y) for x in values for y in values]
    pairs.extend((rng.getrandbits(w), rng.getrandbits(w)) for _ in range(16384))
    for op, kind in enumerate(('+', '-', '*', '/', 'sqrt')):
        for x, y in pairs:
            exact = fp.evaluate(kind, w, x, y)
            native = step(op, x, y)
            if exact != native:
                require(
                    fp.evaluate('is_nan', w, exact) and fp.evaluate('is_nan', w, native),
                    f'wrong f{w} {x:x} {kind} {y:x}: {exact:x} vs {native:x}',
                )
    constants = [
        '0.0',
        '-0.0',
        '3.14159265358979323846264338327950',
        '1.00000005960464477539062500000000000000000000001',
        '1.000000178813934326171875',
        '1.000000059604644775390625',
        '1.00000000000000011102230246251565404236316680908203125',
    ]
    for _ in range(8192):
        digits = rng.randint(1, 10**40 - 1)
        power = rng.randint(-94, 20) if w == 32 else rng.randint(-389, 290)
        constants.append(f'{"-" if rng.getrandbits(1) else ""}{digits}e{power}')
    refused = 0
    for literal in constants:
        native = parse(literal.encode())
        try:
            actual = fp.decimal(literal, w)
        except ValueError:
            require(native % (1 << (w - 1)) in (0, inf), 'rejected a representable decimal')
            refused += 1
        else:
            require(actual == native, f'{literal} rounds differently: {actual:x} vs {native:x}')
    print(
        f'PASS f{w}: {len(pairs) * 5} operations and {len(constants)} decimal conversions, {refused} out of range',
        flush=True,
    )


def main():
    with TemporaryDirectory() as work:
        path = Path(work) / 'oracle.so'
        subprocess.run(
            [
                'cc',
                '-std=c11',
                '-O2',
                '-Wall',
                '-Werror',
                '-fno-fast-math',
                '-ffp-contract=off',
                '-fPIC',
                '-shared',
                '-x',
                'c',
                '-',
                '-lm',
                '-o',
                path,
            ],
            input=SOURCE.encode(),
            timeout=60,
            check=True,
        )
        lib = C.CDLL(str(path))
        for w in (32, 64):
            check(lib, w)


if __name__ == '__main__':
    main()
