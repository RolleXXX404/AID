/* Independent C11 oracle. The untouched bytes include padding and both ends. */
#include "numbers.h"

#ifdef SINGLE
typedef union {float real; uint32_t bits;} Bits;
#define SIGN UINT32_C(0x80000000)
#define INF UINT32_C(0x7f800000)
#else
typedef union {double real; uint64_t bits;} Bits;
#define SIGN UINT64_C(0x8000000000000000)
#define INF UINT64_C(0x7ff0000000000000)
#endif

static uint32_t state=23;
static Bits sample(int n) {
    state=1664525u*state+1013904223u;
    Bits b={.bits=0};
    switch(n&15) {
        case 0: b.bits=SIGN; break;
        case 1: b.bits=INF; break;
        case 2: b.bits=INF | SIGN; break;
        case 3: b.bits=INF | 1; break;
        case 4: b.bits=1; break;
        case 5: break;
        default: b.real=(int32_t)state; break;
    }
    return b;
}

static int same(Bits got, Bits wanted) {
    if ((wanted.bits & ~SIGN)>INF) return (got.bits & ~SIGN)>INF;
    return got.bits==wanted.bits;
}

static int complex_case(void) {
    Aid_Complex a[64], b[66];
    b[0].re=b[0].im=-17;
    b[65].re=b[65].im=37;
    for(int t=0;t<512;++t) {
        Bits re[64], im[64];
        for(int i=0;i<64;++i) {
            re[i]=sample(i+t);
            im[i]=sample(i+t+11);
            a[i].re=re[i].real;
            a[i].im=im[i].real;
        }
        if(transform(a,b+1)) return 1;
        if(b[0].re!=-17||b[0].im!=-17||b[65].re!=37||b[65].im!=37) return 2;
        for(int i=0;i<64;++i) {
            Bits x={.real=b[i+1].re}, y={.real=b[i+1].im};
            im[i].bits^=SIGN;
            if(!same(x,re[i])||!same(y,im[i])) return 3;
        }
    }
    return 0;
}

static int fixed_case(void) {
    Aid_Element a[8], expected[8];
    if(sizeof a[0]!=32) return 4;
    unsigned char *p=(unsigned char *)a;
    unsigned char *q=(unsigned char *)expected;
    for(unsigned t=0;t<128;++t) {
        for(unsigned n=0;n<9;++n) {
            for(unsigned k=0;k<sizeof a;++k) p[k]=q[k]=(unsigned char)(k+t);
            const uint32_t length=n==8 ? UINT32_MAX : n;
            for(unsigned i=1;i<=6;++i) {
                uint64_t v=UINT64_MAX-(t+i)%7;
                a[i].value=v;
                expected[i].value=v+(length<=6 && i<=length);
            }
            if(increment(a+1,length)!=(length>6)) return 5;
            for(unsigned k=0;k<sizeof a;++k) if(p[k]!=q[k]) return 6;
        }
        for(unsigned k=0;k<sizeof a;++k) p[k]=q[k]=(unsigned char)(k+t);
        for(unsigned i=1;i<6;++i) expected[i].id=a[i+1].id;
        if(shift_left(a+1)) return 7;
        for(unsigned k=0;k<sizeof a;++k) if(p[k]!=q[k]) return 8;
    }
    return 0;
}

int test_abi(void) {
    int rc=complex_case();
    return rc?rc:fixed_case();
}
int main(void) {return test_abi();}
