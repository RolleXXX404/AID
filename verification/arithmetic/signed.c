#include "numbers.h"
#define CHECK(x) do { if (!(x)) return 1 + (__LINE__ % 254); } while (0)

static int32_t i32(uint32_t n) {
    return n <= INT32_MAX ? (int32_t)n : -1 - (int32_t)~n;
}

static int64_t i64(uint64_t n) {
    return n <= INT64_MAX ? (int64_t)n : -1 - (int64_t)~n;
}

static uint64_t magnitude(int64_t n) {
    return n < 0 ? 0 - (uint64_t)n : (uint64_t)n;
}

/* Keep the oracle as a division. Clang otherwise folds MAX/b into
   an overflow intrinsic with the very runtime dependency under test. */
static const volatile uint64_t unsigned_limit = UINT64_MAX;

static int one(int64_t a, int64_t b) {
    int32_t x = i32((uint32_t)a), y = i32((uint32_t)b);
    int64_t difference = (int64_t)x - y;
    int32_t cell = 1234567;
    int failed = difference < INT32_MIN || difference > INT32_MAX;
    CHECK(delta(x, y, &cell) == (uint32_t)failed);
    CHECK(cell == (failed ? 1234567 : difference));
    int good32 = y && !(x == INT32_MIN && y == -1);
    int good64 = b && !(a == INT64_MIN && b == -1);
    CHECK(quotient32(x, y) == (good32 ? x / y : 0));
    CHECK(residue32(x, y) == (good32 ? x % y : 0));
    int32_t result[2] = {-13, 27};
    CHECK(divide_pair(x, y, result) == !good32);
    CHECK(result[0] == (good32 ? x / y : -13));
    CHECK(result[1] == (good32 ? x % y : 27));
    CHECK(quotient64(a, b) == (good64 ? a / b : 0));
    CHECK(residue64(a, b) == (good64 ? a % b : 0));
    CHECK(positive(a) == (a == INT64_MIN ? 0 : (a < 0 ? -a : a)));
    int32_t expected = 0;
    if (x >= -32768 && x <= 32767 && y >= -32768 && y <= 32767) {
        int32_t product = x * y;
        expected = product / 256 - (product % 256 < 0);
    }
    CHECK(scaled(x, y) == expected);
    int overflow = (b > 0 && a > INT64_MAX-b) || (b < 0 && a < INT64_MIN-b);
    CHECK(sum64(a, b) == (overflow ? 0 : a + b));
    uint64_t limit = (uint64_t)INT64_MAX + ((a < 0) != (b < 0));
    int fits = b == 0 || magnitude(a) <= limit / magnitude(b);
    CHECK(product64(a, b) == (fits ? a * b : 0));
    uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
    CHECK(unsigned_product64(ua, ub) == ((!ub || ua <= unsigned_limit / ub) ? ua * ub : 0));
    CHECK(roll32(x, y) == i32((uint32_t)x + (uint32_t)y));
    return 0;
}

int test_abi(void) {
    _Static_assert(Aid_const_LOW32 == INT32_MIN && Aid_const_LOW64 == INT64_MIN, "signed constants");
    const int64_t v[] = {INT64_MIN, INT64_MIN+1, INT32_MIN, -32769, -32768, -19, -5,
                         -2, -1, 0, 1, 2, 5, 19, 32767, 32768, INT32_MAX, INT64_MAX};
    for (unsigned i = 0; i < 18; ++i)
        for (unsigned j = 0; j < 18; ++j) CHECK(one(v[i], v[j]) == 0);
    uint64_t n = 991;
    for (unsigned i = 0; i < 65536; ++i) {
        n = n * UINT64_C(6364136223846793005) + 1;
        CHECK(one((int64_t)i - 32768, (int64_t)(n & 65535) - 32768) == 0);
        CHECK(one(i64(n), i < 32768 ? (int64_t)i - 16384 : i64(n << 13)) == 0);
    }
    return 0;
}

int main(void) { return test_abi(); }
