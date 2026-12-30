/* Independent half-open extent oracle for Tide. All inputs are initialized. */
#include "numbers.h"

enum {N = 16384};
static _Alignas(64) Real area[N+2], delta[N];
static const uint32_t cases[][2] = {
    {0,0},{0,1},{0,N},{1,0},{1,1},{1,N-1},{7,11},{17,4097},
    {N-65,65},{N-2,1},{N-1,1},{N-1,0},{N,0},{0,N+1},
    {N-2,3},{N-1,2},{N,1},{N+1,0},{UINT32_MAX,1},{1,UINT32_MAX},
    {UINT32_MAX,UINT32_MAX}
};

static int compare(uint32_t base, uint32_t count, Real gain, int finite) {
    for(unsigned k=0;k<N+2;k++) area[k]=(Real)(k+10);
    int ok=finite && (uint64_t)base+count<=N;
    if(disturb(area+1,delta,base,count,gain)!=(uint32_t)!ok) return __LINE__;
    if(area[0]!=10 || area[N+1]!=N+11) return __LINE__;
    for(unsigned k=0;k<N;k++) {
        Real want=(Real)(k+11);
        if(ok && k>=base && k-base<count) want+=gain*delta[k-base];
        if(area[k+1]!=want) return __LINE__;
    }
    return 0;
}

int test_abi(void) {
    for(unsigned k=0;k<N;k++) delta[k]=(Real)(k%19+1);
    for(unsigned i=0;i<sizeof cases/sizeof cases[0];i++)
        if(compare(cases[i][0],cases[i][1],(Real)0.25,1)) return __LINE__;
    if(compare(10,11,(Real)__builtin_nan(""),0)) return __LINE__;
    if(compare(N,0,(Real)__builtin_inf(),0)) return __LINE__;
    return 0;
}
#ifndef __wasm32__
int main(void) {return test_abi();}
#endif
