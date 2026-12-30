/* Keep the image and the spectrum in caller-owned static storage. */
#include "numbers.h"

static uint32_t image[36866];
static Aid_Complex signal[512];

int test_abi(void) {
    for(unsigned i=0;i<512;++i) {
        signal[i].re=(int)i;
        signal[i].im=-(int)i;
    }
    for(unsigned i=0;i<515;++i) {
        uint32_t bin=i==514 ? UINT32_MAX : i;
        Aid_Complex result={13,31};
        if(fetch_bin(signal,bin,&result)!=(i>=512)) return 1;
        if(i<512) {
            if(result.re!=(int)i || result.im!=-(int)i) return 2;
        } else if(result.re!=13 || result.im!=31) return 3;
    }
    for(unsigned i=0;i<36866;++i) image[i]=i+10;
    const uint64_t indices[]={0,1,63,64,127,36862,36863,36864,UINT32_MAX,UINT64_C(1)<<32,UINT64_MAX};
    for(unsigned a=0;a<11;++a) for(unsigned b=0;b<11;++b) {
        uint64_t i=indices[a], j=indices[b];
        uint32_t v=UINT32_MAX-17*a-b;
        int valid=i<36864 && j<36864;
        uint32_t result=replace_then_read(image+1,i,v,j);
        uint32_t want=valid?(i==j?v:(uint32_t)j+11):0;
        if(result!=want) return 4;
        for(unsigned k=0;k<36866;++k)
            if(image[k]!=(valid && k==i+1 ? v : k+10)) return 5;
        if(valid) image[i+1]=(uint32_t)i+11;
    }
    return 0;
}
int main(void) {return test_abi();}
