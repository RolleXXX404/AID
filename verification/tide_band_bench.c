/* Time two entries in a single native module, individually verified.
 * Alternating order, warmed arrays, read and validate every word afterwards. */
#define _POSIX_C_SOURCE 200809L
#include "numbers.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum {N=16384, start=3, count=N-5, repeats=256};
static _Alignas(64) Real area[N], delta[N];

static uint64_t stamp(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

int main(void) {
    for(unsigned k=0;k<N;k++) delta[k]=(Real)(k%19+1);
    for(unsigned step=0;step<48;step++) {
        for(unsigned position=0;position<2;position++) {
            unsigned which=(step&1)^position;
            for(unsigned k=0;k<N;k++) area[k]=(Real)(k+10);
            uint32_t status=0;
            uint64_t begin=stamp();
            if(which) {
                for(unsigned j=0;j<repeats;j++) status |= covered(area,delta,start,count,0.25);
            } else {
                for(unsigned j=0;j<repeats;j++) status |= disturb(area,delta,start,count,0.25);
            }
            uint64_t elapsed=stamp()-begin;
            if(status!=0) return 1;
            for(unsigned k=0;k<N;k++) {
                Real want=(Real)(k+10);
                if(k>=start && k<start+count) want+=(Real)(repeats/4)*delta[k-start];
                if(area[k]!=want) return 2;
            }
            if(step>=8) printf("%u %u %llu\n",step-8,which,(unsigned long long)elapsed);
        }
    }
    return 0;
}
