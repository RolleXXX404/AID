/* Independent C11 oracle. Compile without contraction or fast math. */
#include "numbers.h"

static Word bits(Real a) {
    Word v;
    __builtin_memcpy(&v, &a, sizeof v);
    return v;
}

static Real real(Word v) {
    Real a;
    __builtin_memcpy(&a, &v, sizeof a);
    return a;
}

enum { N = 192 };
static _Alignas(32) Real xs[N + 2], ys[N + 2];
static Word old_x[N + 2], old_y[N + 2];

static int scenario(unsigned m, uint32_t count) {
    const Word sign = (Word)1 << (8 * sizeof(Word) - 1);
    const Word one = bits((Real)1);
    const Word inf = bits((Real)__builtin_inf());
    const Word tiny = (Word)1 << (sizeof(Word) == 4 ? 23 : 52);
    const Word words[] = {
        0, sign, 1, sign | 1, tiny - 1, tiny, sign | tiny, inf - 1, sign | (inf - 1),
        inf, inf | sign, inf + 1, sign | (inf + tiny / 2), one, one | sign, one + 1, one - 2
    };
    const Word weights[] = {one + 1, one, one | sign, bits((Real)0.5), 0, sign, inf, inf + 1, tiny};
    Real a = real(weights[m]);
    unsigned seed = 0x5d1b3U + count + m;
    for (unsigned i = 0; i < N + 2; ++i) {
        seed = seed * 1664525u + 1013904223u;
        Word x = words[(i + 3 * m) % 17];
        Word y = words[(7 * i + m) % 17];
        if (m == 0) {
            /* Separate rounding yields +0. A fused computation is negative. */
            x = one - 2;
            y = one | sign;
        } else if (i & 1u) {
            x = (Word)seed * (Word)0x100000001b3ULL;
            y = (~(Word)seed) * (Word)0x9e3779b97f4a7c15ULL;
        }
        xs[i] = real(x);
        ys[i] = real(y);
        old_x[i] = x;
        old_y[i] = y;
    }
    /* Natural word alignment only. The first and last words are canaries. */
    if (accumulate(xs + 1, ys + 1, a, count) != (uint32_t)(count > N)) return __LINE__;
    for (unsigned k = 0; k < N + 2; ++k) {
        if (bits(xs[k]) != old_x[k]) return __LINE__;
        Word got = bits(ys[k]);
        if (k == 0 || count > N || k > count) {
            if (got != old_y[k]) return __LINE__;
            continue;
        }
        volatile Real product = a * real(old_x[k]);
        Word expected = bits(real(old_y[k]) + product);
        if (!m && (expected != 0 || got != 0)) return __LINE__;
        if (expected != got && !((expected & ~sign) > inf && (got & ~sign) > inf)) return __LINE__;
    }
    return 0;
}

int test_abi(void) {
    for (unsigned m = 0; m < 9; ++m) {
        for (uint32_t n = 0; n <= N + 2; ++n) {
            int error = scenario(m, n == N + 2 ? UINT32_MAX : n);
            if (error) return error;
        }
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
