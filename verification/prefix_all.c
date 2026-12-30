#include "numbers.h"
enum { CAP=65536 };
static _Alignas(64) uint32_t src[CAP+2], dst[CAP+2];

static uint32_t input_word(uint32_t i){
    return i*UINT32_C(0x9e3779b9)+UINT32_C(0xf8ff0e13);
}

int test_abi(void) {
    const uint32_t sizes[]={0,1,2,3,4,5,7,8,9,15,16,17,31,32,33,63,64,65,191,192,193,256,257,
                            36863,36864,65533,65534,65535,65536,65537,UINT32_MAX};
    for(uint32_t mode=0;mode<2;++mode) {
        for(uint32_t j=0;j<CAP+2;++j) src[j]=input_word(j);
        for(unsigned t=0;t<sizeof sizes/sizeof sizes[0];++t) {
            uint32_t n=sizes[t],len=n>CAP?0:n;
            for(unsigned j=0;j<CAP+2;++j) dst[j]=~input_word(j);
            uint32_t bias=mode?UINT32_MAX-t:0;
            uint32_t rc=mode?add_prefix(src+1,dst+1,n,bias):copy_prefix(src+1,dst+1,n);
            if(rc!=(n>CAP))return 1;
            for(uint32_t j=0;j<CAP+2;++j){
                uint32_t want=j>0&&j<=len?input_word(j)+bias:~input_word(j);
                if(src[j]!=input_word(j))return 2;
                if(dst[j]!=want)return 3;
            }
        }
    }
    return 0;
}
int main(void){return test_abi();}
