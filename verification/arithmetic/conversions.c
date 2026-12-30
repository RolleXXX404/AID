/* Check the mathematical truncation interval before every C cast.
   In particular, avoid undefined C conversions in the negative controls. */
#include "numbers.h"
#define CHECK(v) do { if (!(v)) return 1 + (__LINE__ % 254); } while (0)
typedef uint32_t U;
typedef uint64_t V;

static double as_double(V bits) {
    double x;
    __builtin_memcpy(&x,&bits,8);
    return x;
}
static float as_float(U bits) {
    float x;
    __builtin_memcpy(&x,&bits,4);
    return x;
}

static int check(double f, float g, int64_t n, int32_t x) {
    U count=37;
    int32_t cell=-313, small=-711;
    int64_t wide=-103;
    V huge=7357;
    int ok = f > -1.0 && f < 0x1p32;
    CHECK(to_count(f,&count) == !ok);
    CHECK(count == (ok ? (U)f : 37));
    ok = f > -2147483649.0 && f < 0x1p31;
    CHECK(to_level(f,&cell) == !ok);
    CHECK(cell == (ok ? (int32_t)f : -313));
    ok = (double)g > -2147483649.0 && (double)g < 0x1p31;
    CHECK(truncate32(g,&small) == !ok);
    CHECK(small == (ok ? (int32_t)g : -711));
    ok = f >= -0x1p63 && f < 0x1p63;
    CHECK(truncate64(f,&wide) == !ok);
    CHECK(wide == (ok ? (int64_t)f : -103));
    ok = f > -1.0 && f < 0x1p64;
    CHECK(unsigned64(f,&huge) == !ok);
    CHECK(huge == (ok ? (V)f : 7357));
    CHECK(widen_level(x) == (int64_t)x);
    CHECK(smaller(n) == ((n < INT32_MIN || n > INT32_MAX) ? 0 : (int32_t)n));
    CHECK(positive_word(x) == (x < 0 ? 0 : (U)x));
    return 0;
}

int test_abi(void) {
    const double edges[] = {
        -0x1.0000000000001p63,-0x1p63,-0x1.fffffffffffffp62,
        -2147483649.0,-2147483648.99999,-2147483648.5,-2147483648.0,
        -1.25,-1.0,-0.9999999999,-0.5,-0.0,0.0,0.125,
        2147483647.999999,2147483648.0,4294967295.75,4294967296.0,
        0x1.fffffffffffffp62,0x1p63,0x1.fffffffffffffp63,0x1p64,
        __builtin_inf(),-__builtin_inf(),__builtin_nan("")
    };
    for (U i=0;i<sizeof(edges)/sizeof(edges[0]);++i) {
        CHECK(check(edges[i], (float)edges[i], INT64_MIN, INT32_MIN)==0);
        CHECK(check(edges[i], (float)edges[i], INT64_MAX, INT32_MAX)==0);
    }
    V r=8291;
    for (U i=0;i<65536;++i) {
        r=r*UINT64_C(6364136223846793005)+1;
        V a=(V)r;
        U b=(U)(r>>17);
        int64_t n=a<=INT64_MAX?(int64_t)a:-1-(int64_t)~a;
        int32_t x=b<=INT32_MAX?(int32_t)b:-1-(int32_t)~b;
        int result=check(as_double(a),as_float(b),i%2?n:x,x);
        if (result) return result;
    }
    return 0;
}
int main(void) { return test_abi(); }
