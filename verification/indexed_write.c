/* Check the entire record representation, including both gaps and the tail. */
#include "numbers.h"
static Aid_Counter counters[259];
static uint32_t image[36866];

int test_abi(void) {
    unsigned char *bytes=(unsigned char *)counters;
    for(unsigned i=0;i<sizeof counters;++i) bytes[i]=(unsigned char)(i*11u+91u);
    for(unsigned i=0;i<259;++i) {
        counters[i].tag=19u+i;
        counters[i].value=UINT64_MAX-i;
    }
    const uint64_t high[]={UINT32_MAX,UINT64_C(1)<<32,(UINT64_C(1)<<32)+1,UINT64_MAX};
    for(unsigned trial=0;trial<262;++trial) {
        uint64_t k=trial<258 ? trial : high[trial-258];
        int good=k<257;
        if(increment(counters+1,k,UINT64_C(700),256)!=(unsigned)!good) return 1;
        for(unsigned j=0;j<259;++j){
            if(counters[j].tag!=19u+j) return 2;
            if(counters[j].value!=UINT64_MAX-j+(good&&j==k+1?700u:0u)) return 3;
            for(unsigned pos=0;pos<32;++pos) {
                if((pos>=4 && pos<8) || (pos>=16 && pos<24)) continue;
                unsigned i=32*j+pos;
                if(bytes[i]!=(unsigned char)(i*11u+91u)) return 4;
            }
        }
        if(good)counters[k+1].value=UINT64_MAX-(k+1);
    }
    for(unsigned j=0;j<36866;++j) image[j]=j+17u;
    const unsigned indices[]={0,1,63,64,127,36862,36863,36864,UINT32_MAX};
    for(unsigned t=0;t<sizeof indices/sizeof indices[0];++t) {
        unsigned k=indices[t];
        int good=k<36864;
        if(replace_pixel(image+1,k,UINT32_MAX)!=(good?k+18u:0u)) return 5;
        for(unsigned j=0;j<36866;++j)
            if(image[j]!=(good&&j==k+1?UINT32_MAX:j+17u)) return 6;
        if(good)image[k+1]=k+18u;
    }
    return 0;
}
int main(void) {return test_abi();}
