#include "numbers.h"
static uint32_t data[65538];

int test_abi(void) {
    const uint32_t sizes[]={0,1,2,7,8,9,16,63,64,65,191,192,193,256,257,32768,65534,65535,65536,65537,UINT32_MAX};
    const unsigned len=sizeof sizes/sizeof sizes[0];
    for(unsigned a=0;a<len;++a) {
        uint32_t n=sizes[a],k=n>65536?0:n;
        uint32_t v=UINT32_MAX-3*a;
        for(unsigned j=0;j<65538;++j) data[j]=17u+j;
        if(fill_prefix(data+1,n,v,65535)!=k) return 1;
        for(unsigned j=0;j<65538;++j)
            if(data[j]!=(j>0 && j<=k?v:17u+j))return 2;
        if(frozen(n)!=(n<=8?n:9))return 3;
        for(unsigned b=0;b<len;++b) {
            uint32_t cut=sizes[b];
            if(stop_before(n,cut)!=(k<cut?k:cut))return 4;
            if(nested_limits(n,cut)!=(n<=192 && cut<=192?n*192u:0))return 5;
        }
    }
    return 0;
}
int main(void){return test_abi();}
