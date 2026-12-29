/* Time one 32-word transform. Opaque native objects, no LTO or allocation. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <time.h>
#include "entrypoints.h"

static _Alignas(64) uint32_t src[64][LANES], tmp[64][LANES], dst[64][LANES];

static uint64_t now(void) {
    struct timespec time;
    assert(clock_gettime(CLOCK_MONOTONIC, &time) == 0);
    return (uint64_t)time.tv_sec * 1000000000 + time.tv_nsec;
}

static uint64_t measure(int fused) {
    for (unsigned j = 0; j < 64; ++j)
        for (unsigned i = 0; i < LANES; ++i)
            dst[j][i] = UINT32_MAX;
    uint32_t errors = 0;
    uint64_t begin = now();
    if (fused) {
        for (unsigned n = 0; n < REPS; ++n) {
            unsigned k = n & 63;
            errors |= floor32_then_cap32(src[k], dst[k]);
        }
    } else {
        for (unsigned n = 0; n < REPS; ++n) {
            unsigned k = n & 63;
            uint32_t code = floor32(src[k], tmp[k]);
            if (code == 0) code = cap32(tmp[k], dst[k]);
            errors |= code;
        }
    }
    uint64_t delta = now() - begin;
    assert(!errors && delta);
    for (unsigned k = 0; k < 64; ++k)
        for (unsigned i = 0; i < LANES; ++i) {
            uint32_t x = src[k][i];
            uint32_t expected = x < 16 ? 16 : x > 235 ? 235 : x;
            assert(dst[k][i] == expected);
        }
    return delta;
}

int main(void) {
    uint32_t x = 33;
    for (unsigned k = 0; k < 64; ++k)
        for (unsigned i = 0; i < LANES; ++i) {
            x = x * 1664525u + 1013904223u;
            src[k][i] = x >> 24;
        }
    for (int n = -4; n < PAIRS; ++n) {
        uint64_t elapsed[2];
        unsigned first = (unsigned)n & 1;
        elapsed[first] = measure(first);
        elapsed[!first] = measure(!first);
        if (n >= 0)
            printf("%d %" PRIu64 " %" PRIu64 "\n", n, elapsed[0], elapsed[1]);
    }
    return 0;
}
