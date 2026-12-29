/* Check the combined program against wide integer arithmetic.
   The runner supplies a preprocessor definition for the chosen coefficient. */
#include <stdint.h>
#ifdef __wasm32__
extern uint32_t gain_then_blend(const uint32_t *, const uint32_t *, uint32_t *);
#else
#include "entrypoints.h"
#endif

int test_cases(void) {
    for (unsigned i = 0; i < 4096; ++i) {
        uint32_t x[3], b[3], out[5];
        for (unsigned j = 0; j < 3; ++j) {
            x[j] = (i / 4 + 39 * j) & 255;
            b[j] = (i / 16 + 97 * j) & 255;
        }
        if (i & 1) x[(i/4) % 3] = 256;
        if (i & 2) b[(i/8) % 3] = UINT32_MAX;
        for (unsigned j = 0; j < 5; ++j) out[j] = UINT32_MAX - i - j;
        uint32_t expected = i & 1 ? 7 : i & 2 ? 8 : 0;
        if (gain_then_blend(x, b, out + 1) != expected) return 1;
        for (unsigned j = 0; j < 5; ++j) {
            uint32_t word = UINT32_MAX - i - j;
            if (j && j < 4 && !expected) {
                uint64_t sum = (uint64_t)x[j-1] * SCALE + b[j-1];
                word = sum > 255 ? 255 : (uint32_t)sum;
            }
            if (out[j] != word) return 2;
        }
    }
    return 0;
}

#ifndef __wasm32__
int main(void) {
    return test_cases();
}
#endif
