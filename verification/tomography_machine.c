/* Independent scatter oracle, freestanding C11. No FP contraction. */
#include "numbers.h"

enum { N=192, D=512, V=256, M=N*N, R=N*V, CAP=V*D };
static _Alignas(32) Real x[M+2], d[CAP+2], work[2*M+2];
static Aid_Ray plan[R];
static Real expected[D];

static Word code(Real value) {
    Word word;
    __builtin_memcpy(&word,&value,sizeof word);
    return word;
}

static Real phantom(unsigned j) {
    if(j%53==0) return -(Real)0;
    if(j%61==0) return (Real)(j%2 ? 0x1p24 : -0x1p24);
    return (Real)((int)(j*31u%257)-128)/(Real)101;
}

static void setup(void) {
    x[0]=(Real)-7; x[M+1]=(Real)35;
    for(unsigned i=0;i<M;++i) x[i+1]=phantom(i);
    for(unsigned r=0;r<R;++r) {
        Aid_Ray *ray=plan+r;
        ray->weight=(Real)(r%31)/(Real)31;
        ray->vertical=(r+r/N)%2;
        ray->base=r%3==0?319:(r%3==1?0:r%320);
    }
}

static void clear(void) {
    for(unsigned i=0;i<CAP+2;++i) d[i]=(Real)-67;
    for(unsigned i=0;i<2*M+2;++i) work[i]=(Real)37;
}

static int unchanged(void) {
    for(unsigned i=0;i<CAP+2;++i) if(d[i]!=(Real)-67) return __LINE__;
    for(unsigned i=0;i<2*M+2;++i) if(work[i]!=(Real)37) return __LINE__;
    return 0;
}

static uint32_t submit(uint32_t views) {
    return forward(x+1,d+1,plan,views,work+1);
}

static int invalid(void) {
    clear();
    const uint32_t bad[]={0,257,UINT32_MAX};
    for(unsigned i=0;i<3;++i)
        if(submit(bad[i])!=1 || unchanged()) return __LINE__;
    const unsigned probes[]={0,N-1,96*N-1,R-1};
    for(unsigned i=0;i<4;++i) {
        const unsigned r=probes[i];
        Aid_Ray good=plan[r];
        plan[r].base=320;
        if(submit(V)!=r+2 || unchanged()) return __LINE__;
        plan[r]=good;
        plan[r].vertical=2;
        if(submit(V)!=r+2 || unchanged()) return __LINE__;
        plan[r]=good;
        const Real weights[]={(Real)-0.25,(Real)1,(Real)__builtin_inf(),(Real)__builtin_nan("")};
        for(unsigned j=0;j<4;++j) {
            plan[r].weight=weights[j];
            if(submit(V)!=r+2 || unchanged()) return __LINE__;
        }
        plan[r]=good;
    }
    return 0;
}

static int valid(unsigned views) {
    clear();
    /* The next, unused row is invalid for all partial passes. */
    unsigned rows=N*views;
    if(views<V) plan[rows].vertical=2;
    if(submit(views)) return __LINE__;
    if(views<V) plan[rows].vertical=(rows+views)%2;
    if(d[0]!=-67 || work[0]!=37 || work[2*M+1]!=37 || x[0]!=-7 || x[M+1]!=35) return __LINE__;
    for(unsigned i=views*D+1;i<CAP+2;++i) if(d[i]!=-67) return __LINE__;
    for(unsigned k=0;k<M;++k) {
        if(code(x[k+1])!=code(phantom(k)) || code(work[k+1])!=code(x[k+1])) return __LINE__;
        if(code(work[M+k+1])!=code(x[(k%N)*N+k/N+1])) return __LINE__;
    }
    for(unsigned v=0;v<views;++v) {
        for(unsigned i=0;i<D;++i) expected[i]=0;
        for(unsigned j=0;j<N;++j) {
            unsigned r=v*N+j;
            Aid_Ray p=plan[r];
            if(p.base!=(r%3==0?319:(r%3==1?0:r%320)) ||
               p.weight!=(Real)(r%31)/(Real)31 || p.vertical!=(r+v)%2) return __LINE__;
            for(unsigned k=0;k<N;++k) {
                Real y=x[1+(p.vertical?k*N+j:j*N+k)];
                unsigned i=p.base+k;
                volatile Real first=((Real)1-p.weight)*y;
                volatile Real second=p.weight*y;
                expected[i]+=first;
                expected[i+1]+=second;
            }
        }
        for(unsigned k=0;k<D;++k)
            if(code(d[1+v*D+k])!=code(expected[k])) return __LINE__;
    }
    return 0;
}

int test_abi(void) {
    setup();
    int status=invalid();
    if(status) return status;
    const unsigned views[]={1,3,96,256};
    for(unsigned i=0;i<4;++i) {
        status=valid(views[i]);
        if(status) return status;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
