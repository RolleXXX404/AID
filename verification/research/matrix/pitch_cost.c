/* Host timing only. Both kernels use externally linked, validated code.
   Geometry is known before timing. Check every output after each sample. */
#define _POSIX_C_SOURCE 200809L
#include "surfaces.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { TILES = 256, LOOPS = 1024, ROW = 8, COUNT = 64 };
extern uint32_t FLAT(const WORD *, WORD *);

static WORD input[TILES * ROW * 64];
static WORD output[TILES][COUNT];

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return UINT64_C(1000000000) * (uint64_t)t.tv_sec + (uint64_t)t.tv_nsec;
}

static uint64_t time_calls(unsigned pitch, int direct) {
    uint32_t error = 0;
    const uint64_t start = now();
    if (direct) {
        for (unsigned step = 0; step < LOOPS; ++step) {
            for (unsigned tile = 0; tile < TILES; ++tile) {
                const WORD *src = input + tile * ROW * pitch;
                error |= WINDOW(src, output[tile], pitch);
            }
        }
    } else if (pitch == ROW) {
        /* No packing is necessary when a tile is already contiguous. */
        for (unsigned step = 0; step < LOOPS; ++step)
            for (unsigned tile = 0; tile < TILES; ++tile)
                error |= FLAT(input + tile * COUNT, output[tile]);
    } else {
        WORD packed[COUNT];
        for (unsigned step = 0; step < LOOPS; ++step) {
            for (unsigned tile = 0; tile < TILES; ++tile) {
                const WORD *src = input + tile * ROW * pitch;
                for (unsigned r = 0; r < ROW; ++r)
                    memcpy(packed + r * ROW, src + r * pitch, ROW * sizeof(WORD));
                error |= FLAT(packed, output[tile]);
            }
        }
    }
    const uint64_t duration = now() - start;
    if (error || !duration) abort();
    for (unsigned t = 0; t < TILES; ++t)
        for (unsigned i = 0; i < COUNT; ++i)
            if (output[t][i] != input[(t * ROW + i % ROW) * pitch + i / ROW]) abort();
    memset(output, 0, sizeof output);
    return duration;
}

int main(void) {
    for (size_t i = 0; i < sizeof input / sizeof input[0]; ++i)
        input[i] = (WORD)((i + 1) * UINT64_C(0xb72d4b8d279d51ad));
    const unsigned strides[] = {8, 13, 31, 64};
    for (unsigned round = 0; round < ROUNDS + 2; ++round) {
        for (unsigned k = 0; k < 4; ++k) {
            unsigned pitch = strides[(k + round) % 4];
            unsigned first = (round + REVERSE) % 2;
            uint64_t ns[2];
            ns[first] = time_calls(pitch, first);
            ns[1 - first] = time_calls(pitch, !first);
            if (round >= 2)
                printf("%u %u %u %" PRIu64 " %" PRIu64 "\n",
                       pitch, first, TILES * LOOPS, ns[0], ns[1]);
        }
    }
    return 0;
}
