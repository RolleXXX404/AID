/* Check the public, packed argument independently of the generated offsets. */
#include "numbers.h"

_Static_assert(sizeof(Aid_Work)==416 && _Alignof(Aid_Work)==8,"workspace footprint");
_Static_assert(offsetof(Aid_Work,src)==0 && offsetof(Aid_Work,tags)==72,"read-only members");
_Static_assert(offsetof(Aid_Work,rows)==96 && offsetof(Aid_Work,dst)==352,"edited members");

static struct Inputs {
    uint64_t before;
    Aid_Progress state;
    uint64_t between;
    Aid_Work work;
    uint64_t after;
} live, expected;

static void reset(struct Inputs *s,uint32_t iteration) {
    unsigned char *p=(unsigned char *)s;
    for(unsigned i=0;i<sizeof *s;i++) p[i]=0;
    s->before=3; s->between=5; s->after=7;
    s->state.iteration=iteration;
    s->state.marker=123;
    for(unsigned i=0;i<17;i++) s->work.src[i]=UINT32_MAX-i;
    for(unsigned i=0;i<3;i++) s->work.tags[i]=UINT64_MAX-i;
    for(unsigned i=0;i<16;i++) {
        s->work.rows[i].index=17;
        s->work.rows[i].stamp=99;
        s->work.dst[i]=3*i;
    }
}

int test_abi(void) {
    const uint32_t iters[]={0,1,998,999,1000,UINT32_MAX};
    const uint32_t deltas[]={0,1,6,7,8,UINT32_MAX};
    for(unsigned i=0;i<6;i++) for(unsigned j=0;j<6;j++) {
        const uint32_t n=iters[i], x=deltas[j];
        reset(&live,n); reset(&expected,n);
        uint32_t status=n>=1000?1:x>7?2:0;
        if(!status) {
            expected.state.iteration=n+1;
            expected.state.marker=expected.work.tags[0];
            for(unsigned k=0;k<16;k++) {
                expected.work.rows[k].index=k;
                expected.work.rows[k].stamp=expected.work.tags[1];
                expected.work.dst[k]=expected.work.src[k+1]+x;
            }
        }
        if(advance(&live.state,&live.work,x)!=status) return __LINE__;
        for(unsigned k=0;k<sizeof live;k++)
            if(((unsigned char *)&live)[k]!=((unsigned char *)&expected)[k]) return __LINE__;
    }
    return 0;
}
#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
