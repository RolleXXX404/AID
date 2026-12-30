#include "numbers.h"

#define CHECK(expr) do { if (!(expr)) return __LINE__; } while (0)

/* The oracle reads the entire result, including unchanged outputs on error.
   Reconstruct quotient * divisor + remainder in the corresponding word. */
static int one(uint64_t a, uint64_t b) {
    uint32_t x = (uint32_t)a, d = (uint32_t)b;
    uint32_t out32[2] = {391, 392};
    uint64_t out64[2] = {999, 1000};
    uint32_t table[7] = {44,55,66,77,88,99,111};
    CHECK(split32(x, d, out32) == !d);
    CHECK(split64(a, b, out64) == !b);
    CHECK(lane(x, table) == table[x % 7]);
    if (d) {
        CHECK(out32[0] == x / d && out32[1] == x % d);
        CHECK(out32[1] < d && x == d * out32[0] + out32[1]);
    } else {
        CHECK(out32[0] == 391 && out32[1] == 392);
    }
    if (b) {
        CHECK(out64[0] == a / b && out64[1] == a % b);
        CHECK(out64[1] < b && a == b * out64[0] + out64[1]);
    } else {
        CHECK(out64[0] == 999 && out64[1] == 1000);
    }
    return 0;
}

int test_abi(void) {
    uint64_t limits[12] = {0, 1, 2, 3, 7, 31, 32, UINT32_MAX, UINT64_C(1)<<32,
                           UINT64_C(1)<<63, UINT64_MAX - 1, UINT64_MAX};
    for (unsigned i = 0; i < 12; ++i)
        for (unsigned j = 0; j < 12; ++j) CHECK(one(limits[i], limits[j]) == 0);
    uint64_t n = 7171;
    for (unsigned i = 0; i < 65536; ++i) {
        n = n * UINT64_C(6364136223846793005) + 1;
        CHECK(one(n, i < 32768 ? i : (n >> 21) ^ (n << 31)) == 0);
    }
    return 0;
}

int main(void) { return test_abi(); }
