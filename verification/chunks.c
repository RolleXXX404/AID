/* No system headers or host services are required in the guest. */
#include "numbers.h"
enum { IMAGE=36864, WORDS=1536 };
static TestReal image[IMAGE+2];
static uint32_t data[WORDS+2];
static uint32_t small[16];

static uint32_t initial(unsigned i) {
    return 17u + UINT32_C(2654435761) * i;
}

int test_abi(void) {
    for(unsigned i=0;i<IMAGE+2;++i) image[i]=(TestReal)((int)i-18432);
    if(process_image(image+1)) return 1;
    for(unsigned i=0;i<IMAGE+2;++i) {
        TestReal want=(TestReal)((int)i-18432);
        if(i>0 && i<=IMAGE) want*=0.5;
        if(image[i]!=want) return 2;
    }
    for(unsigned cut=0;cut<=25;++cut) {
        uint32_t stop=cut==25?UINT32_MAX:cut;
        unsigned used=cut<24?cut:24;
        for(unsigned i=0;i<WORDS+2;++i) data[i]=initial(i);
        if(stamp(data+1,stop,WORDS-1)!=used) return 3;
        uint32_t expected=initial(cut);
        for(unsigned i=0;i<WORDS;++i) {
            uint32_t value=i<used*64?i/64:initial(i+1);
            if(data[i+1]!=value) return 4;
            expected=(expected*33u)^value;
        }
        if(data[0]!=initial(0) || data[WORDS+1]!=initial(WORDS+1)) return 5;
        if(checksum(data+1,initial(cut))!=expected) return 6;
    }
    uint32_t total=0;
    for(unsigned i=0;i<16;++i) small[i]=initial(i);
    for(unsigned i=0;i<4;++i)
        for(unsigned j=0;j<2;++j) total=total*9u+small[i*4+j]+small[j*8+i];
    if(nested(small)!=total) return 7;
    uint32_t last[4]={0};
    total=0;
    for(unsigned i=0;i<4;++i)
        for(unsigned j=0;j<4;++j) {
            last[j]=total;
            total+=small[j*3+1]+j+i;
        }
    if(reordered(small)!=total) return 8;
    for(unsigned i=0;i<16;++i)
        if(small[i]!=(i<12 && i%3==0?last[i/3]:initial(i))) return 9;
    return 0;
}
int main(void) {return test_abi();}
