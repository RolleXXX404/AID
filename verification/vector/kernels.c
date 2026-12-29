/* Paired timing of standalone data code. The optional functions come from
   local, hash-checked fixtures, never from their build products. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef uint32_t mix(uint32_t *, const uint32_t *, const uint32_t *, uint32_t);
typedef uint32_t bias(uint64_t *, uint64_t);
typedef uint32_t convert(const uint32_t *, uint32_t *);
typedef uint64_t parity(uint64_t *, const uint64_t *, const uint64_t *, const uint64_t *);
#define DECL(P) extern mix P##_mix8; extern bias P##_bias7; \
                extern convert P##_convert16; extern parity P##_stripe
DECL(base);
DECL(exclusive);
DECL(isa);
DECL(simd);
#define FOUR(f) {base_##f, exclusive_##f, isa_##f, simd_##f}
static mix *const mix_impl[] = FOUR(mix8);
static bias *const bias_impl[] = FOUR(bias7);
static convert *const convert_impl[] = FOUR(convert16);
static parity *const parity_impl[] = FOUR(stripe);
static _Alignas(64) uint32_t x[32], y[32], dst[32];
static _Alignas(64) uint64_t a[72], b[72], c[72], out[72];

static uint64_t nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

static void prepare(void) {
    uint64_t k = 7;
    for (unsigned i = 0; i < 72; ++i) {
        k = k * UINT64_C(6364136223846793005) + 1;
        a[i] = k;
        b[i] = (k >> 32) + i;
        c[i] = ~k + k / 3;
        out[i] = 0;
        if (i < 32) {
            x[i] = (uint32_t)(k >> 3);
            y[i] = (uint32_t)(k >> 25);
            dst[i] = 0;
        }
    }
}

static void verify(unsigned v, unsigned d) {
    prepare();
    if (mix_impl[v](dst+d, x+d, y+d, 113) != 8) abort();
    for (unsigned i = d; i < 8+d; ++i)
        if (dst[i] != ((x[i] + y[i]) ^ 113)) abort();
    uint64_t before[8];
    for (unsigned i = d; i < 7+d; ++i) before[i] = a[i];
    if (bias_impl[v](a+d, UINT64_MAX) != 7) abort();
    for (unsigned i = d; i < 7+d; ++i)
        if (a[i] != before[i]-1) abort();
    if (convert_impl[v](x+d, dst+d) != 16) abort();
    for (unsigned i = d; i < 16+d; ++i)
        if (dst[i] != (0xff000000u | ((x[i] & 255) << 16) |
                       (x[i] & 0xff00u) | ((x[i] >> 16) & 255))) abort();
    if (parity_impl[v](out+d, a+d, b+d, c+d) != 512) abort();
    for (unsigned i = d; i < 64+d; ++i)
        if (out[i] != (a[i] ^ b[i] ^ c[i])) abort();
}

static uint64_t sample(unsigned v, unsigned task, unsigned count) {
    unsigned d = task % 2;
    uint64_t sum = 0;
    switch (task / 2) {
        case 0:
            for (unsigned i = 0; i < count; ++i) {
                sum += mix_impl[v](dst+d, x+d, y+d, i);
                sum += dst[d+(i&7)];
            }
            break;
        case 1:
            for (unsigned i = 0; i < count; ++i) {
                sum += bias_impl[v](a+d, i);
                sum += a[d+3];
            }
            break;
        case 2:
            for (unsigned i = 0; i < count; ++i) {
                sum += convert_impl[v](x+d, dst+d);
                sum += dst[d+(i&15)];
            }
            break;
        case 3:
            for (unsigned i = 0; i < count; ++i) {
                sum += parity_impl[v](out+d, a+d, b+d, c+d);
                sum += out[d+(i&63)];
            }
            break;
        /* Delayed consumption avoids a scalar read directly following each store. */
        case 4:
            for (unsigned i = 0; i < count; ++i) sum += mix_impl[v](dst+d, x+d, y+d, i);
            for (unsigned i = 0; i < 8; ++i) sum += dst[d+i];
            break;
        case 5:
            for (unsigned i = 0; i < count; ++i) sum += bias_impl[v](a+d, i);
            for (unsigned i = 0; i < 7; ++i) sum += a[d+i];
            break;
        case 6:
            for (unsigned i = 0; i < count; ++i) sum += convert_impl[v](x+d, dst+d);
            for (unsigned i = 0; i < 16; ++i) sum += dst[d+i];
            break;
        case 7:
            for (unsigned i = 0; i < count; ++i) sum += parity_impl[v](out+d, a+d, b+d, c+d);
            for (unsigned i = 0; i < 64; ++i) sum += out[d+i];
            break;
        default: abort();
    }
    return sum;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    unsigned rounds = (unsigned)strtoul(argv[1], NULL, 10);
    unsigned count = (unsigned)strtoul(argv[2], NULL, 10);
    for (unsigned v = 0; v < 4; ++v)
        for (unsigned d = 0; d < 2; ++d) verify(v, d);
    for (unsigned task = 0; task < 16; ++task) {
        uint64_t checksum = 0;
        for (unsigned block = 0; block < rounds+4; ++block) {
            uint64_t times[4];
            for (unsigned pos = 0; pos < 4; ++pos) {
                unsigned v = (block + (block & 4 ? 3-pos : pos)) % 4;
                prepare();
                uint64_t start = nanos();
                uint64_t result = sample(v, task, count);
                times[v] = nanos() - start;
                if (!block && !pos) checksum = result;
                if (checksum != result || !times[v]) abort();
            }
            if (block >= 4) {
                printf("%u %u %" PRIu64, task, block-4, checksum);
                for (unsigned i = 0; i < 4; ++i) printf(" %" PRIu64, times[i]);
                putchar('\n');
            }
        }
    }
    return 0;
}
