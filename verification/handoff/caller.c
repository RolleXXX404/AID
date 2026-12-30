/* This client is linked twice with the SAME adapter object. The first
   linkage supplies arbitrary status codes. The second uses real AID code. */
#include "declarations.h"

#define CHECK(x) do { if (!(x)) return 1 + (__LINE__ % 254); } while (0)
typedef uint32_t U;

#if ONAIR
extern U handoff(const U *, const U *, const U *, U *, U *, U *);
static U request[16], locks[1], samples[16], plan[21], scratch[16], output[16];
static U invoke(void) { return handoff(request, locks, samples, plan, scratch, output); }
#else
extern U handoff(const U *, U *);
static U source[1], pool[6];
static U invoke(void) { return handoff(source, pool); }
#endif

#if SCRIPTED
static U count, failed, status[3];

static U step(U site, int args) {
    if (count != site || !args) failed = 1;
    count++;
    return status[site];
}

#if ONAIR
U arm(U *p, const U *g, U k) {
    return step(0, p == plan && g == request && k == 0x87654321u);
}
U bus(const U *x, const U *g, const U *pad, U *w) {
    return step(1, x == samples && g == plan && pad == plan + 16 && w == scratch);
}
U quantize(U *y, const U *w) {
    return step(2, y == output && w == scratch);
}
#else
U fill(U *p, U x) {
    return step(0, p == pool + 1 && x == 0x87654321u);
}
U take(const U *p) {
    return step(1, p == pool + 2);
}
#endif

int test_abi(void) {
    const U choices[] = {0, 1, 2, 0x7fffffffu, 0x80000000u, 0xffffffffu};
#if ONAIR
    locks[0] = 0x87654321u;
#else
    source[0] = 0x87654321u;
#endif
    const U sites = ONAIR ? 3 : 2;
    for (U i = 0; i < (ONAIR ? 216u : 36u); ++i) {
        count = failed = 0;
        U code = i;
        for (U j = 0; j < sites; ++j) {
            status[j] = choices[code % 6];
            code /= 6;
        }
        U expected = 0;
        while (expected < sites && status[expected] == 0) ++expected;
        CHECK(invoke() == (expected != sites));
        CHECK(!failed && count == expected + (expected != sites));
    }
    return 0;
}

#elif ONAIR
int test_abi(void) {
    const U mark = 0x87654321u;
    /* 257 admissible weights, then failures at the first and second calls. */
    for (U n = 0; n < 259; ++n) {
        const U weight = n % 257;
        request[1] = weight;
        locks[0] = n == 257 ? 8 : 0;
        for (U i = 0; i < 21; ++i) plan[i] = mark;
        for (U i = 0; i < 16; ++i) {
            scratch[i] = output[i] = mark;
            samples[i] = (i * 17041u + n * 1009u) & 65535u;
        }
        if (n == 258) samples[15] = 65536;
        CHECK(invoke() == (n > 256));
        CHECK(plan[20] == mark);
        for (U i = 0; i < 16; ++i) {
            const U gain = i % 4 == 1 ? weight : 0;
            const U pad = (256 - gain) * 32768;
            CHECK(plan[i] == (n == 257 ? mark : (i == 1 ? weight : 0)));
            CHECK(plan[16 + i % 4] == (n == 257 ? mark : pad));
            const U wide = pad + gain * ((i / 4 * 4 * 17041u + n * 1009u) & 65535u);
            CHECK(scratch[i] == (n > 256 ? mark : wide));
            CHECK(output[i] == (n > 256 ? mark : (wide + 128) / 256));
        }
    }
    return 0;
}
#else
int test_abi(void) {
    for (U n = 0; n < 260; ++n) {
        const U value = n < 258 ? n : (n == 258 ? 0x80000000u : 0xffffffffu);
        source[0] = value;
        for (U i = 0; i < 6; ++i) pool[i] = 0x10101010u + i;
        CHECK(invoke() == (value > 255));
        CHECK(source[0] == value);
        for (U i = 0; i < 6; ++i) {
            const int wrote = i > 0 && i < 5 && value <= 255;
            CHECK(pool[i] == (wrote ? value : 0x10101010u + i));
        }
    }
    return 0;
}
#endif

int main(void) { return test_abi(); }
