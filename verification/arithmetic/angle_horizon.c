/* The reference object has only its symbols prefixed for this paired call. */
#include "numbers.h"

extern Aid_Launch ref_launch(Real,Real,Aid_Ray *);

static int compare(Real b, Real h) {
    Aid_Ray first={0}, second={0};
    unsigned char *x=(unsigned char*)&first;
    unsigned char *y=(unsigned char*)&second;
    for (unsigned j=0;j<sizeof first;++j) x[j]=y[j]=(unsigned char)(j*31u+9);
    Aid_Launch expected=ref_launch(b,h,&first);
    if (launch(b,h,&second)!=expected) return 1;
    for (unsigned j=0;j<sizeof first;++j) {
        if (x[j]!=y[j]) return 2;
        if (expected!=0 && x[j]!=(unsigned char)(j*31u+9)) return 3;
    }
    return 0;
}

int test_abi(void) {
    const Real edge[]={-0.0,0.0,0.00001,0.0009765625,0.015625,0.125,0.25,1.0,128.0,
                      __builtin_inf(),-__builtin_inf(),__builtin_nan("")};
    for (unsigned j=0;j<sizeof edge/sizeof edge[0];++j)
        for (unsigned k=0;k<sizeof edge/sizeof edge[0];++k) {
            int rc=compare(edge[j],edge[k]);
            if(rc) return rc;
        }
    for (uint32_t j=0;j<65536;++j) {
        Real b=(Real)(1+(j*11939u)%65536u)/(Real)512;
        Real h=(Real)(512u+j)/(Real)524288;
        int rc=compare(b,h);
        if(rc) return rc;
    }
    return 0;
}

int main(void) {return test_abi();}
