/* Independent IEEE witnesses distinguish address order, f32 products
 * promoted too late, and a single rounding of the product plus accumulator. */
#include "numbers.h"

enum {N = 16384};
static _Alignas(64) float f[N];
static _Alignas(64) double d[N];

int test_abi(void) {
    if(norm32(f)!=0 || norm64(d)!=0 || power(f)!=0) return __LINE__;
    f[0]=-1; d[0]=-1; f[1]=1; d[1]=1;
    if(norm32(f)!=2 || norm64(d)!=2 || power(f)!=2) return __LINE__;
    f[0]=0x1p12f; d[0]=0x1p27;
    for(unsigned i=1;i<8;i++) {f[i]=1;d[i]=1;}
    /* Every one is lost to rounding when the large square comes first. */
    if(norm32(f)!=0x1p24f || norm64(d)!=0x1p54 || power(f)!=16777223.0)
        return __LINE__;
    f[0]=1; d[0]=1; f[7]=0x1p12f; d[7]=0x1p27;
    if(norm32(f)!=16777224.0f || norm64(d)!=18014398509481992.0 || power(f)!=16777223.0)
        return __LINE__;
    for(unsigned i=2;i<8;i++) {f[i]=0;d[i]=0;}
    f[1]=0x1.0016a8p0f; d[1]=0x1.000000402p0;
    /* Fused one-round results would end in aa and 1, respectively. */
    if(norm32(f)!=0x1.0016a8p1f || norm64(d)!=0x1.000000402p1) return __LINE__;
    f[0]=0; f[1]=0; d[0]=0; d[1]=0;
    f[N-1]=0x1p75f; d[N-1]=3;
    if(!__builtin_isinf(norm32(f)) || power(f)!=0x1p150 || norm64(d)!=9) return __LINE__;
    f[N-1]=__builtin_nanf(""); d[N-1]=__builtin_nan("");
    if(!__builtin_isnan(norm32(f)) || !__builtin_isnan(norm64(d)) || !__builtin_isnan(power(f)))
        return __LINE__;
    return 0;
}
#ifndef __wasm32__
int main(void) {return test_abi();}
#endif
