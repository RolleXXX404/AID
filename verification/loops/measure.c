/* Time seven immutable implementations through the same indirect call sites. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef uint32_t reduce(const uint32_t *, uint32_t);
typedef uint32_t prefix(const uint32_t *, uint64_t);
typedef uint32_t sample(const _Atomic uint32_t *);
typedef uint32_t pick(const uint32_t *);
typedef uint32_t convert(const uint32_t *, uint32_t *);
typedef uint64_t stripe(uint64_t *, const uint64_t *, const uint64_t *, const uint64_t *);
struct Impl {
    reduce *sum, *scan;
    prefix *bound;
    sample *poll;
    pick *select;
    convert *pixels;
    stripe *parity;
};
#define DECL(p)                                                                                              \
    extern reduce p##_sum64, p##_scan64;                                                                     \
    extern prefix p##_prefix64;                                                                              \
    extern sample p##_sample;                                                                                \
    extern pick p##_aid_pick;                                                                                \
    extern convert p##_convert16;                                                                            \
    extern stripe p##_stripe
#define ENTRY(p) {p##_sum64, p##_scan64, p##_prefix64, p##_sample, p##_aid_pick, p##_convert16, p##_stripe}
DECL(full);
DECL(automatic);
DECL(single);
DECL(two);
DECL(four);
DECL(eight);
DECL(sixteen);
static const struct Impl impl[] = {ENTRY(full), ENTRY(automatic), ENTRY(single), ENTRY(two),
                                   ENTRY(four), ENTRY(eight),     ENTRY(sixteen)};
enum { VERSIONS = 7, TASKS = 9, WARMUP = 7, ROWS = 1024 };
static _Alignas(64) uint32_t data[64], dst[16], lanes[2][ROWS][16];
static _Alignas(64) uint64_t a[64], b[64], c[64], out[64];
static _Atomic uint32_t ready[2];
static uint32_t seed = 197;
static uint32_t fresh(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}
static uint64_t ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t))
        abort();
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}
static void prepare(void) {
    ready[0] = 4;
    ready[1] = 7;
    for (unsigned i = 0; i < 64; i++) {
        data[i] = fresh();
        a[i] = fresh();
        b[i] = (uint64_t)fresh() << 32;
        c[i] = fresh();
    }
    for (unsigned i = 0; i < ROWS; i++)
        for (unsigned k = 0; k < 16; k++) {
            uint32_t word = fresh();
            lanes[0][i][k] = (word & 0x00ff0000u) + (word % 64) + 1;
            lanes[1][i][k] = (i % 7 == 0) ? 0 : ((word & 0xffff0000u) + (word % 96));
        }
}
static void check(const struct Impl *f) {
    uint32_t sum = 0, scan = 3, pre = 0;
    for (unsigned i = 0; i < 64; i++) {
        sum += data[i] ^ 3;
        if (i)
            scan = (scan * 5) ^ data[i];
        if (i >= 3)
            pre += data[i];
    }
    if (f->sum(data, 3) != sum || f->scan(data, 3) != scan || f->bound(data, 64) != pre ||
        f->bound(data, UINT64_C(0x100000004)) != 99 || f->poll(ready) != 5 || f->poll(ready + 1) != 7)
        abort();
    if (f->pixels(data, dst) != 16 || f->parity(out, a, b, c) != 512)
        abort();
    for (unsigned i = 0; i < 64; i++)
        if (out[i] != (a[i] ^ b[i] ^ c[i]))
            abort();
    for (unsigned i = 0; i < 16; i++)
        if (dst[i] != (0xff000000u | ((data[i] & 255) << 16) | (data[i] & 0xff00u) | ((data[i] >> 16) & 255)))
            abort();
    for (unsigned kind = 0; kind < 2; kind++)
        for (unsigned i = 0; i < ROWS; i++) {
            uint32_t best = 0;
            for (unsigned k = 0; k < 16; k++) {
                uint32_t w = lanes[kind][i][k], n = w % 65536;
                if (n && n <= 64 && w < 0x80000000u) {
                    uint32_t score = n * (1 + (w / 65536) % 256) * 16 + k;
                    if (score > best)
                        best = score;
                }
            }
            if (f->select(lanes[kind][i]) != best)
                abort();
        }
}

static uint64_t measure(const struct Impl *f, unsigned task, unsigned count) {
    uint64_t total = 0;
    switch (task) {
    case 0:
        for (unsigned i = 0; i < count; i++)
            total += f->sum(data, i);
        break;
    case 1:
        for (unsigned i = 0; i < count; i++)
            total += f->scan(data, i);
        break;
    case 2:
        for (unsigned i = 0; i < count; i++)
            total += f->bound(data, data[i % 64] % 70);
        break;
    case 3:
    case 4:
        for (unsigned i = 0; i < count; i++)
            total += f->poll(ready + (task - 3));
        break;
    case 5:
    case 6:
        for (unsigned i = 0; i < count; i++)
            total += f->select(lanes[task - 5][i % ROWS]);
        break;
    case 7:
        for (unsigned i = 0; i < count; i++) {
            total += f->pixels(data, dst);
            total += dst[i % 16];
        }
        break;
    case 8:
        for (unsigned i = 0; i < count; i++) {
            total += f->parity(out, a, b, c);
            total += out[i % 64];
        }
        break;
    default:
        abort();
    }
    return total;
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    const unsigned rounds = (unsigned)strtoul(argv[1], NULL, 10),
                   count = (unsigned)strtoul(argv[2], NULL, 10);
    prepare();
    for (unsigned v = 0; v < VERSIONS; v++)
        check(impl + v);
    for (unsigned t = 0; t < TASKS; t++) {
        uint64_t expected = 0;
        for (unsigned block = 0; block < WARMUP + rounds; block++) {
            uint64_t times[VERSIONS];
            for (unsigned j = 0; j < VERSIONS; j++) {
                unsigned v = (block + (block / VERSIONS % 2 ? VERSIONS - j : j)) % VERSIONS;
                uint64_t start = ns();
                uint64_t value = measure(impl + v, t, count);
                times[v] = ns() - start;
                if (!block && !j)
                    expected = value;
                if (value != expected || !times[v])
                    abort();
            }
            if (block >= WARMUP) {
                printf("%u %u %" PRIu64, t, block - WARMUP, expected);
                for (unsigned v = 0; v < VERSIONS; v++)
                    printf(" %" PRIu64, times[v]);
                putchar('\n');
            }
        }
    }
    return 0;
}
