/* Reference results use prefix counts and closed forms, independent of lowering. */
#include "flags.h"

struct client {
    _Bool (*any)(const uint32_t *, uint32_t, _Bool);
    _Bool (*parity)(const uint32_t *, uint32_t, _Bool);
    _Bool (*toggles)(uint32_t, _Bool);
    _Bool (*done)(uint32_t, _Bool);
    uint32_t (*advanced)(_Bool, uint32_t);
};

static const struct client modes[] = {
#include "modes.inc"
};

static uint32_t sample(uint32_t seed, uint32_t i) {
    if ((i * 19 + seed * 3) % 17 == 0) return 1;
    return (seed + 5 * i) % 19 == 0 ? UINT32_MAX : 0;
}

int test_abi(void) {
    for (unsigned mode = 0; mode < sizeof modes / sizeof modes[0]; ++mode) {
        const struct client *api = &modes[mode];
        for (uint32_t seed = 0; seed < 256; ++seed) {
            uint32_t data[32];
            for (unsigned i = 0; i < 32; ++i) data[i] = sample(seed, i);
            unsigned ones = 0, nonzero = 0;
            for (uint32_t k = 0; k < 36; ++k) {
                uint32_t n = k == 35 ? UINT32_MAX : k == 34 ? UINT32_C(0x80000000) : k;
                if (n > 0 && n <= 32) {
                    ones += data[n - 1] == 1;
                    nonzero += data[n - 1] != 0;
                }
                for (uint32_t b = 0; b < 2; ++b) {
                    if (api->any(data, n, b) != (n <= 32 && b && nonzero)) return __LINE__;
                    if (api->parity(data, n, b) != (n <= 32 && ((ones + b) & 1))) return __LINE__;
                    if (api->toggles(n, b) != (n < 31 ? b : !b)) return __LINE__;
                    if (api->done(n, b) != (!b && n < 11)) return __LINE__;
                    if (api->advanced(b, n) != ((n < 17 ? n : 17) + b) / 2) return __LINE__;
                }
            }
            for (unsigned i = 0; i < 32; ++i)
                if (data[i] != sample(seed, i)) return __LINE__;
        }
    }
    return 0;
}

int main(void) { return test_abi(); }
