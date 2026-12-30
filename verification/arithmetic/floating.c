/* Independent C11 oracle with separate rounding after every basic operation. */
#include "numbers.h"
#define CHECK(v) do { if (!(v)) return 1 + (__LINE__ % 254); } while (0)
typedef uint32_t U;
typedef uint64_t V;

static U bits(float x) { U v; __builtin_memcpy(&v,&x,4); return v; }
static V wide(double x) { V v; __builtin_memcpy(&v,&x,8); return v; }
static float f32(U n) { float x; __builtin_memcpy(&x,&n,4); return x; }
static double f64(V n) { double x; __builtin_memcpy(&x,&n,8); return x; }

/* All NaNs belong to one comparison class. Zero signs must still agree. */
static int same32(float x, float y) {
    return bits(x)==bits(y) || (__builtin_isnan(x) && __builtin_isnan(y));
}
static int same64(double x, double y) {
    return wide(x)==wide(y) || (__builtin_isnan(x) && __builtin_isnan(y));
}
static U category(U n) {
    n &= 0x7fffffffu;
    if (n > 0x7f800000u) return 0;
    if (n == 0x7f800000u) return 1;
    if (!n) return 2;
    if (n < 0x800000u) return 3;
    return 4;
}

static int one(V u, V v, V w) {
    float x=f32((U)u), y=f32((U)v), z=f32((U)w);
    double a=f64(u), b=f64(v), c=f64(w);
    CHECK(same32(adjust(x,y), x*y + 0.125f));
    CHECK(same32(blend32(x,y,z), x*y+z));
    CHECK(same64(blend64(a,b,c), a*b+c));
    CHECK(same64(root(a),__builtin_sqrt(a)));
    CHECK(same64(divide(a,b),a/b));
    CHECK(same32(negate(x),-x));
    CHECK(same32(magnitude(x),__builtin_fabsf(x)));
    CHECK(classify(x)==category((U)u));
    double slot=b;
    int bad=(u & UINT64_C(0x7fffffffffffffff))>=UINT64_C(0x7ff0000000000000);
    CHECK(finite_sample(a,&slot)==(U)bad);
    CHECK(wide(slot)==(bad ? v : u));
    int32_t n=(U)u<=INT32_MAX ? (int32_t)u : -1-(int32_t)~(U)u;
    CHECK(wide(measure(n))==wide((double)n));
    CHECK(bits(to_f32(u))==bits((float)u));
    CHECK(same32(narrow(a),(float)a));
    CHECK(same64(widen(x),(double)x));
    float terms[8]={x,y,z,1.0f,-z,-y,-x,0.125f};
    float total=0;
    for (U j=0; j<8; ++j) total+=terms[j];
    CHECK(same32(sum_samples(terms),total));
    CHECK(same64(peak_value(a,b),a>=b?a:b));
    return 0;
}

int test_abi(void) {
    CHECK(bits(rounded_once())==0x3f800001u);
    CHECK(wide(offset64())==wide(Aid_const_PRECISE));
    CHECK(bits(Aid_const_OFFSET)==bits(0.125f));
    /* A fused implementation returns a small nonzero number. */
    CHECK(bits(blend32(0x1.000002p0f,0x1.fffffcp-1f,-1.0f))==0);
    CHECK(wide(blend64(0x1.0000000000001p0,0x1.ffffffffffffep-1,-1.0))==0);
    const V edge[]={
        0,1,2,0x007fffffu,0x00800000u,0x3f800000u,0x7f7fffffu,0x7f800000u,
        0x7f800001u,0x7fc00000u,0x80000000u,0x80000001u,0xbf800000u,0xff800000u,
        UINT64_C(0x000fffffffffffff),UINT64_C(0x0010000000000000),UINT64_C(0x3ff0000000000000),
        UINT64_C(0x7fefffffffffffff),UINT64_C(0x7ff0000000000000),UINT64_C(0x7ff0000000000001),
        UINT64_C(0x7ff8000000000000),UINT64_C(0x8000000000000000),UINT64_C(0x8000000000000001),
        UINT64_C(0xbff0000000000000),UINT64_C(0xfff0000000000000),UINT64_MAX,
    };
    const U count=(U)(sizeof(edge)/sizeof(edge[0]));
    for (U i=0; i<count; ++i)
        for (U j=0; j<count; ++j) {
            int error=one(edge[i],edge[j],edge[(i+3*j)%count]);
            if (error) return error;
        }
    V r=823;
    for (U i=0; i<16384; ++i) {
        V a = r = r*UINT64_C(6364136223846793005)+1;
        V b = r = r*UINT64_C(6364136223846793005)+1;
        V c = r = r*UINT64_C(6364136223846793005)+1;
        int error=one(a,b,c);
        if (error) return error;
    }
    return 0;
}
int main(void) { return test_abi(); }
