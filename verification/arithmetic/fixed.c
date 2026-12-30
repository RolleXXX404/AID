#include "fixed.h"
#define CHECK(v) do { if (!(v)) return 1 + (__LINE__ % 254); } while (0)

/* Independent oracle using a positive denominator and the distance
   to the two neighbouring multiples. No overflowing signed C operations. */
static uint64_t nearest(uint64_t a, uint64_t d) {
    uint64_t q = a/d, r = a%d;
    return q + (r > d-r || (r == d-r && (q & 1)));
}
static uint64_t shifted(uint64_t a, unsigned k) {
    if (k > 64) return 0;
    if (k == 64) return a > (UINT64_C(1) << 63);
    return nearest(a, UINT64_C(1) << k);
}
static int64_t signed_nearest(int64_t a, unsigned k) {
    if (!k) return a;
    uint64_t n = a < 0 ? 0 - (uint64_t)a : (uint64_t)a;
    uint64_t r = shifted(n, k);
    return a < 0 ? -(int64_t)r : (int64_t)r;
}
static int64_t third(int64_t a) {
    uint64_t n = a < 0 ? 0 - (uint64_t)a : (uint64_t)a;
    return a < 0 ? -(int64_t)nearest(n,3) : (int64_t)nearest(n,3);
}

#define CHECK_UNSIGNED(W, H, x, y) do { \
    CHECK(add_sat_u##W(x,y) == ((H)-(x)<(y) ? (H) : (x)+(y))); \
    CHECK(sub_sat_u##W(x,y) == ((x)<(y) ? 0 : (x)-(y))); \
    CHECK(third_u##W(x) == nearest(x,3)); \
    CHECK(shift_even_u##W(x,k) == shifted(x,k)); \
} while (0)

#define CHECK_SIGNED(W, L, H, x, y) do { \
    CHECK(add_sat_i##W(x,y) == ((y)>0 && (x)>(H)-(y) ? (H) : \
                                (y)<0 && (x)<(L)-(y) ? (L) : (x)+(y))); \
    CHECK(sub_sat_i##W(x,y) == ((y)<0 && (x)>(H)+(y) ? (H) : \
                                (y)>0 && (x)<(L)+(y) ? (L) : (x)-(y))); \
    CHECK(third_i##W(x) == third(x)); \
    CHECK(shift_even_i##W(x,k) == signed_nearest(x,k)); \
} while (0)

static int one(uint64_t a, uint64_t b, unsigned k) {
    uint32_t u = (uint32_t)a, v = (uint32_t)b;
    int32_t x = u <= INT32_MAX ? (int32_t)u : -1 - (int32_t)~u;
    int32_t y = v <= INT32_MAX ? (int32_t)v : -1 - (int32_t)~v;
    int64_t p = a <= INT64_MAX ? (int64_t)a : -1 - (int64_t)~a;
    int64_t q = b <= INT64_MAX ? (int64_t)b : -1 - (int64_t)~b;
    CHECK_UNSIGNED(32, UINT32_MAX, u, v);
    CHECK_UNSIGNED(64, UINT64_MAX, a, b);
    CHECK_SIGNED(32, INT32_MIN, INT32_MAX, x, y);
    CHECK_SIGNED(64, INT64_MIN, INT64_MAX, p, q);
    return 0;
}

int test_abi(void) {
    const uint64_t edge[] = {0, 1, 2, 3, 5, 6, 7, INT32_MAX, (uint32_t)INT32_MIN, UINT32_MAX,
                             INT64_MAX, (uint64_t)INT64_MIN, UINT64_MAX-1, UINT64_MAX};
    for (unsigned i=0; i<14; ++i)
        for (unsigned j=0; j<14; ++j)
            for (unsigned k=0; k<=65; ++k)
                CHECK(one(edge[i], edge[j], k)==0);
    uint64_t x = 777;
    for (unsigned t=0; t<65536; ++t) {
        x = x*UINT64_C(6364136223846793005)+1;
        CHECK(one(x, x^(x>>31), t%66) == 0);
    }
    return 0;
}
int main(void) { return test_abi(); }
