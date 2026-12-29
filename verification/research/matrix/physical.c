/* Test-only signatures. The source is an entire 128-word surface and
   the logical output is a contiguous 8 x 8 tile. No production ABI. */
#include <stdint.h>
extern uint32_t from_surface32(const uint32_t *, uint32_t *);
extern uint32_t from_surface64(const uint64_t *, uint64_t *);

static uint64_t seed = UINT64_C(0xb6f31d0785f6ea70);
static uint64_t word(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

#define CHECK(v)                                                                                   \
    do {                                                                                           \
        if (!(v))                                                                                  \
            return __LINE__;                                                                       \
    } while (0)
int test_cases(void) {
    for (unsigned trial = 0; trial < 1024; ++trial) {
        uint32_t a[128], b[128], x[66], y[66];
        uint64_t c[128], d[128], u[66], v[66];
        /* Populate two entire images with complementary padding. */
        for (unsigned i = 0; i < 128; ++i) {
            uint64_t sample = word();
            c[i] = sample;
            a[i] = (uint32_t)sample;
            int pixel = i / 13 >= 2 && i % 13 >= 3 && i % 13 < 11;
            d[i] = pixel ? sample : ~sample;
            b[i] = (uint32_t)d[i];
        }
        for (unsigned i = 0; i < 66; ++i) {
            x[i] = y[i] = trial;
            u[i] = v[i] = UINT64_MAX - trial;
        }
        CHECK(!from_surface32(a, x + 1) && !from_surface32(b, y + 1));
        CHECK(!from_surface64(c, u + 1) && !from_surface64(d, v + 1));
        for (unsigned j = 0; j < 8; ++j) {
            for (unsigned i = 0; i < 8; ++i) {
                unsigned dst = 1 + j * 8 + i, src = (i + 2) * 13 + 3 + j;
                CHECK(x[dst] == a[src] && y[dst] == x[dst]);
                CHECK(u[dst] == c[src] && v[dst] == u[dst]);
            }
        }
        CHECK(x[0] == trial && x[65] == trial && y[0] == trial && y[65] == trial);
        CHECK(u[0] == UINT64_MAX - trial && u[65] == u[0] && v[0] == u[0] && v[65] == u[0]);
    }
    return 0;
}
#ifndef __wasm32__
int main(void) { return test_cases(); }
#endif
