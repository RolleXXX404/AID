/* Check the address of every record through its layout, including padding.
   Front's floating arithmetic and the mixed-width block example have
   independent C oracles. No inactive row contributes to an expected value. */
#include "numbers.h"

#ifdef FRONT
/* Keep the freestanding test harness independent of a guest C library. */
#if defined(__clang__)
#define COPY(dst,src) __builtin_memcpy_inline(&(dst),&(src),sizeof(dst))
#else
#define COPY(dst,src) ((dst)=(src))
#endif

static int equal_totals(const Aid_Totals *l, const Aid_Totals *r) {
    const unsigned char *a=(const unsigned char *)l;
    const unsigned char *b=(const unsigned char *)r;
    for (unsigned i=0; i<sizeof *l; ++i) if(a[i]!=b[i]) return 0;
    return 1;
}

static void accumulate(Real *sum, Real *correction, Real input) {
    Real value=input-*correction;
    Real updated=*sum+value;
    *correction=(updated-*sum)-value;
    *sum=updated;
}

static uint32_t sample_state=48623;
static Real next_sample(void) {
    sample_state=1664525u*sample_state+1013904223u;
    return (Real)(sample_state>>7)*((sample_state&4u)?(Real)0.03125:(Real)-0.125);
}

int test_abi(void) {
    for (unsigned run=0;run<1024;++run) {
        Aid_Cell input[6];
        for(unsigned j=0;j<6;++j) {
            input[j].rho=next_sample();
            input[j].u=next_sample();
            input[j].v=next_sample();
            input[j].p=next_sample();
            input[j].ink=next_sample();
            input[j].mx=next_sample();
            input[j].my=next_sample();
            input[j].energy=next_sample();
            input[j].dye=next_sample();
        }
        for(unsigned n=0;n<9;++n) {
            uint32_t length=n==8?UINT32_MAX:n;
            Aid_Totals ref={1,2,3,4,5,0,0,0,0,0}, out;
            COPY(out,ref);
            Aid_Cell src[6];
            for(unsigned k=0;k<6;++k) {
                COPY(src[k],input[k]);
                if(k>=length || length>6) {
                    src[k].rho=src[k].mx=src[k].my=src[k].energy=src[k].dye=__builtin_nan("");
                    continue;
                }
                accumulate(&ref.mass,&ref.cm,src[k].rho);
                accumulate(&ref.x,&ref.cx,src[k].mx);
                accumulate(&ref.y,&ref.cy,src[k].my);
                accumulate(&ref.heat,&ref.ce,src[k].energy);
                accumulate(&ref.pigment,&ref.cq,src[k].dye);
            }
            if(integrate(src,length,&out)!=(length>6)) return 1;
            if(!equal_totals(&ref,&out)) return 2;
        }
    }
    return 0;
}
#else
int test_abi(void) {
    Aid_Sample src[6];
    for(unsigned n=0;n<6;++n) {
        unsigned char *bytes=(unsigned char*)&src[n];
        for(unsigned j=0;j<sizeof src[n];++j) bytes[j]=(unsigned char)(42+j+n);
        src[n].id=121+n;
        src[n].reading=UINT64_MAX-137*n;
    }
    if(first(src)!=121) return 1;
    for(unsigned i=0;i<9;++i) {
        uint32_t n=i==8?UINT32_MAX:i;
        if(pick(src,n)!=(n<6?src[n].reading:0)) return 2;
        uint64_t dst[8]={0,1,2,3,4,5,6,7};
        if(extract(src,n,dst+1)!=(n>6)) return 3;
        if(dst[0]!=0||dst[7]!=7) return 4;
        for(uint32_t j=0;j<6;++j) {
            uint64_t expected=n<=6 && j<n ? src[j].reading : j+1;
            if(dst[j+1]!=expected) return 5;
        }
    }
    return 0;
}
#endif
int main(void) {return test_abi();}
