/* Check the boundary on either side of every possible starting offset. */
#include "numbers.h"

static _Alignas(32) uint32_t data[1026];

int test_abi(void) {
    const uint32_t counts[] = {0, 1, 2, 7, 8, 15, 16, 17, 127, 255, 256, 257, UINT32_MAX};
    for (unsigned offset = 0; offset <= 770; ++offset) {
        uint32_t base = offset == 770 ? UINT32_MAX : offset;
        for (unsigned r = 0; r < sizeof counts / sizeof *counts; ++r) {
            uint32_t n = counts[r], delta = 129u + offset;
            for (unsigned i = 0; i < 1026; ++i) data[i] = UINT32_MAX - i;
            int accept = base <= 768 && n <= 256;
            if (bias_span(data + 1, base, n, delta) != (unsigned)!accept) return __LINE__;
            for (unsigned i = 0; i < 1026; ++i) {
                uint32_t want = UINT32_MAX - i;
                if (accept && i > base && i <= base + n) want += delta;
                if (data[i] != want) return __LINE__;
            }
        }
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
