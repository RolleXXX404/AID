/* Time only the host call and its input preparation. The original interface
   needs 54 scalar words. The new one borrows six whole records. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "typed.h"

extern uint32_t ref_integrate(const Real *, Aid_Totals *);
enum { BLOCKS=128, WIDTH=6, CALLS=131072, PAIRS=40 };
static Aid_Cell cells[BLOCKS][WIDTH];

static uint64_t ticks(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec*UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void prepare(unsigned n) {
    for (unsigned j=0;j<BLOCKS;++j) for (unsigned i=0;i<WIDTH;++i) {
        Real r=(Real)(1+((n+j*17+i)%82))/(Real)81;
        Real u=(Real)(int)(i+11)/(Real)23;
        Real v=-(Real)(int)j/(Real)27;
        Real p=r*(Real)1.3;
        Real q=(Real)0.03125*(Real)i;
        cells[j][i]=(Aid_Cell){r,u,v,p,q,r*u,r*v,(Real)2.5*p+(Real)0.5*r*(u*u+v*v),r*q};
    }
}

static uint64_t run(int typed, Aid_Totals *out) {
    uint32_t status=0;
    uint64_t start=ticks();
    if(typed) {
        for (unsigned k=0;k<CALLS;++k)
            status |= integrate(cells[k%BLOCKS],out);
    } else {
        for (unsigned k=0;k<CALLS;++k) {
            Real buf[54];
            const Aid_Cell *row=cells[k%BLOCKS];
            for (unsigned j=0;j<WIDTH;++j) {
                const Aid_Cell s=row[j];
                const Real values[9]={s.rho,s.u,s.v,s.p,s.ink,s.mx,s.my,s.energy,s.dye};
                for (unsigned l=0;l<9;++l) buf[j*9+l]=values[l];
            }
            status |= ref_integrate(buf,out);
        }
    }
    uint64_t elapsed=ticks()-start;
    if (status) abort();
    return elapsed;
}

static int order(const void *p, const void *q) {
    uint64_t a=*(const uint64_t*)p, b=*(const uint64_t*)q;
    return (a>b)-(a<b);
}

int main(void) {
    uint64_t times[2][PAIRS];
    for (int n=-4;n<PAIRS;++n) {
        prepare((unsigned)(n+11));
        Aid_Totals sums[2]={0};
        int first=(n+4)%2;
        uint64_t a=run(first,&sums[first]), b=run(!first,&sums[!first]);
        if (memcmp(&sums[0],&sums[1],sizeof sums[0])) return 1;
        if (n>=0) {
            times[first][n]=a;
            times[!first][n]=b;
        }
    }
    for (int version=0;version<2;++version) {
        uint64_t *a=times[version];
        printf("f%u %s totals_ns",(unsigned)sizeof(Real)*8,version?"loan":"copy");
        for (int n=0;n<PAIRS;++n) printf(" %" PRIu64,a[n]);
        qsort(a,PAIRS,sizeof(a[0]),order);
        printf("\n%d calls per sample, %d pairs, median %.3f ns/block p95 %.3f ns/block\n",
               CALLS,PAIRS,(a[19]+a[20])/(2.0*CALLS),(double)a[37]/CALLS);
    }
    return 0;
}
