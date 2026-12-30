/* Independent bounds, overlapping block edges and the base address in C11. */
#include "numbers.h"

static int copy_test(void) {
    const uint64_t input_offsets[]={0,1,2,3,4,5,UINT32_MAX,UINT64_C(1)<<32,UINT64_MAX};
    const uint32_t output_offsets[]={0,1,2,3,4,5,UINT32_MAX};
    uint32_t source[5]={71,72,73,74,75};
    for (unsigned i=0;i<9;++i) for(unsigned j=0;j<7;++j) {
        uint64_t start=input_offsets[i];
        uint32_t pos=output_offsets[j], code=start>3?1:pos>3?2:0;
        uint32_t out[7]={42,0,1,2,3,4,99};
        if(copy_at(source,start,out+1,pos)!=code || out[0]!=42 || out[6]!=99) return 1;
        for(unsigned k=0;k<5;++k) {
            uint32_t wanted=!code && k>=pos && k-pos<2 ? source[start+k-pos] : k;
            if(out[k+1]!=wanted) return 2;
        }
    }
    uint32_t row[4]={9,17,0,0};
    if(duplicate_pair(row) || row[0]!=9 || row[1]!=17 || row[2]!=9 || row[3]!=17) return 3;
    return 0;
}

static int band_test(void) {
    for(unsigned a=0;a<35;++a) for(unsigned b=0;b<36;++b) {
        uint32_t start=a==34?UINT32_MAX:a;
        uint64_t offset=b==35?UINT64_MAX:b==34?(UINT64_C(1)<<32):b;
        Real source[64], out[66], reference[66];
        for(unsigned j=0;j<64;++j) source[j]=(Real)(5*j+1);
        for(unsigned j=0;j<66;++j) out[j]=reference[j]=(Real)(2*j+3);
        unsigned status=start>32?1:offset>31?2:0;
        if(!status) for(unsigned k=0;k<32;++k) {
            reference[1+offset+k]+=source[start+k]*(Real)0.75;
            reference[2+offset+k]+=source[start+k]*(Real)0.25;
        }
        if(add_band(source,start,out+1,offset,(Real)0.25)!=status) return 4;
        for(unsigned j=0;j<66;++j) if(out[j]!=reference[j]) return 5;
    }
    return 0;
}

int test_abi(void) {
    int code=copy_test();
    return code?code:band_test();
}
int main(void) {return test_abi();}
