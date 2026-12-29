/* No library functions in the cross-target oracle. Check all public words
   and their neighbors on success and on the two different refusal paths. */
#include <stdint.h>
typedef uint32_t W;
#ifdef __wasm32__
extern W floor32(const W *, W *);
extern W cap32(const W *, W *);
extern W floor32_then_cap32(const W *, W *);
extern W transform(const W *, const W *, W *);
extern W bias3(const W *, const W *, W *);
extern W transform_then_bias3(const W *, const W *, const W *, W *);
extern W transpose(const uint64_t *, uint64_t *);
extern W restore(const uint64_t *, uint64_t *);
extern W transpose_then_restore(const uint64_t *, uint64_t *);
#else
#include "entrypoints.h"
#endif

static W state = 0x321f763u;
static W next(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

#define VERIFY(v) do { if (!(v)) return __LINE__; } while (0)
int test_cases(void) {
    for (unsigned r = 0; r < 4096; ++r) {
        W x[32], tmp[32], stage[34], single[34];
        for (unsigned i = 0; i < 32; ++i)
            x[i] = next() & (r % 2 ? 255u : UINT32_MAX);
        for (unsigned i = 0; i < 34; ++i)
            stage[i] = single[i] = r;
        VERIFY(floor32(x, tmp) == 0);
        VERIFY(cap32(tmp, stage+1) == 0);
        VERIFY(floor32_then_cap32(x, single+1) == 0);
        for (unsigned i = 0; i < 34; ++i) {
            W v = r;
            if (i && i < 33) {
                W word = x[i-1];
                v = word < 16 ? 16 : word > 235 ? 235 : word;
            }
            VERIFY(stage[i] == v && single[i] == v);
        }

        uint64_t src[6], transposed[6], dst1[8], dst2[8];
        for (unsigned i = 0; i < 6; ++i)
            src[i] = ((uint64_t)next() << 32) | i;
        for (unsigned i = 0; i < 8; ++i)
            dst1[i] = dst2[i] = 0x7fffffffffffffffu;
        VERIFY(transpose(src, transposed) == 0);
        VERIFY(restore(transposed, dst1+1) == 0);
        VERIFY(transpose_then_restore(src, dst2+1) == 0);
        for (unsigned i = 0; i < 8; ++i) {
            uint64_t word = i && i < 7 ? src[i-1] : 0x7fffffffffffffffu;
            VERIFY(dst1[i] == word && dst2[i] == word);
        }

        W a[3], b[9], bias[3], y[3], out1[5], out2[5];
        for (unsigned i = 0; i < 3; ++i) {
            a[i] = next() & ((r / 8) % 2 ? 15 : 255);
            bias[i] = next() & 255;
            for (unsigned j = 0; j < 3; ++j)
                b[3*i+j] = next() & ((r / 8) % 2 ? 7 : 255);
        }
        for (unsigned i = 0; i < 5; ++i)
            out1[i] = out2[i] = UINT32_MAX-i;
        W flags = r % 8;
        if (flags & 1) a[r % 3] = 256;
        if (flags & 2) b[r % 9] = UINT32_MAX;
        if (flags & 4) bias[r % 3] = 256;
        W expected = flags & 3 ? 1 : flags & 4 ? 2 : 0;
        W code = transform(a, b, y);
        if (!code) code = bias3(y, bias, out1+1);
        VERIFY(code == expected);
        VERIFY(transform_then_bias3(a, b, bias, out2+1) == expected);
        for (unsigned i = 0; i < 5; ++i) {
            W word = UINT32_MAX-i;
            if (!expected && i && i < 4) {
                uint64_t total = bias[i-1];
                for (unsigned k = 0; k < 3; ++k)
                    total += (uint64_t)a[k] * b[3*k+i-1];
                word = total < 255 ? (W)total : 255;
            }
            VERIFY(out1[i] == word && out2[i] == word);
        }
    }
    return 0;
}
#ifndef __wasm32__
int main(void) {
    return test_cases();
}
#endif
