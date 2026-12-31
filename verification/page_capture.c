/* Check the entire history, including both neighbours of every live prefix. */
#include "capture.h"

enum { Width = 384, Pages = 16, Words = Pages * Width };

static _Alignas(64) uint32_t history[Words + 2];
static _Alignas(64) uint32_t values[Width];

static int one(uint32_t tick, uint32_t n) {
    for (unsigned j = 0; j < Width; ++j) values[j] = 0xa0000000u + j;
    for (unsigned k = 0; k < Words + 2; ++k) history[k] = 0x60000000u + k;
    uint32_t rc = capture(values, &history[1], tick, n);
    if (rc != (uint32_t)(n > Width)) return __LINE__;
    unsigned first = (tick % Pages) * Width + 1;
    unsigned last = first + (n <= Width ? n : 0);
    for (unsigned k = 0; k < Words + 2; ++k) {
        uint32_t expected = (first <= k && k < last)
                              ? (0xa0000000u + (k - first)) : (0x60000000u + k);
        if (history[k] != expected) return __LINE__;
    }
    for (unsigned j = 0; j < Width; ++j) {
        if (values[j] != 0xa0000000u + j) return __LINE__;
    }
    return 0;
}

int test_abi(void) {
    for (unsigned page = 0; page < Pages; ++page) {
        for (unsigned n = 0; n <= Width + 1; ++n) {
            unsigned tick = page + Pages * n;
            int err = one(tick, n);
            if (err) return err;
        }
    }
    if (one(UINT32_MAX, Width) || one(UINT32_MAX, UINT32_MAX)) return __LINE__;
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
