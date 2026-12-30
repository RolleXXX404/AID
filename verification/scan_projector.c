/* Paired timing on one locally linked module. Both paths use the same
 * geometry. Matrix preparation and all pass comparisons are outside timers. */
#define _POSIX_C_SOURCE 200809L
#include "module.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef SINGLE
typedef float Real;
#define TYPE "f32"
#else
typedef double Real;
#define TYPE "f64"
#endif
enum {N=192, D=512, V=96, PIXELS=N*N, ROWS=N*V, USED=D*V, CAP=256*D, SAMPLES=40, REPEATS=3};
static _Alignas(64) Real image[PIXELS], scratch[PIXELS*2], expected[USED], output[2][CAP];
static _Alignas(64) Aid_Ray plan[256*N], original[ROWS];
static Aid_Shift shifts[ROWS];
static uint32_t vertical[V];

static uint64_t stamp(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static void legacy(Real *dst) {
    memset(dst,0,sizeof expected);
    for(unsigned i=0;i<N;++i)
        for(unsigned j=0;j<N;++j) scratch[j*N+i]=image[i*N+j];
    for(unsigned v=0;v<V;++v) {
        const Real *plane=vertical[v]?scratch:image;
        for(unsigned j=0;j<N;++j) {
            Aid_Shift s=shifts[v*N+j];
            for(unsigned k=0;k<N;k+=32)
                project(plane+j*N+k,dst+v*D+s.base+k,s.weight);
        }
    }
}

static void grouped(Real *dst) {
    if(forward(image,dst,plan,V,scratch)) abort();
}

static void pack(void) {
    for(unsigned i=0;i<ROWS;++i)
        plan[i]=(Aid_Ray){.weight=shifts[i].weight,.base=shifts[i].base,.vertical=vertical[i/N]};
}

static void series(const double *us) {
    putchar('[');
    for(unsigned i=0;i<SAMPLES;++i) printf("%s%.6f", i?",":"", us[i]);
    putchar(']');
}

int main(int argc,char **argv) {
    if(argc!=2) return 1;
    FILE *f=fopen(argv[1],"rb");
    if(!f || fread(image,sizeof image,1,f)!=1 || fread(original,sizeof original,1,f)!=1 ||
       fread(expected,sizeof expected,1,f)!=1 || fgetc(f)!=EOF || ferror(f)) return 2;
    fclose(f);
    for(unsigned i=0;i<ROWS;++i) {
        Aid_Ray p=original[i];
        if(!(p.weight>=0 && p.weight<1) || p.base>=320 || p.vertical>1) return 3;
        if(!(i%N)) vertical[i/N]=p.vertical;
        if(p.vertical!=vertical[i/N]) return 4;
        shifts[i]=(Aid_Shift){.weight=p.weight,.base=p.base};
    }
    double prep[SAMPLES],times[2][SAMPLES];
    for(unsigned trial=0;trial<SAMPLES+8;++trial) {
        uint64_t t=stamp();
        pack();
        uint64_t latency=stamp()-t;
        if(memcmp(original,plan,sizeof original)) return 5;
        if(trial>=8) prep[trial-8]=latency/1000.0;
        for(unsigned j=0;j<2;++j) {
            unsigned mode=(trial&1)^j;
            Real *dst=output[mode^((trial/2)&1)];
            void (*pass)(Real*)=mode?grouped:legacy;
            t=stamp();
            for(unsigned k=0;k<REPEATS;++k) pass(dst);
            latency=stamp()-t;
            if(memcmp(dst,expected,sizeof expected) || memcmp(original,plan,sizeof original)) return 6;
            if(trial>=8) times[mode][trial-8]=latency/(1000.0*REPEATS);
        }
    }
    printf("{\"profile\":\"native\",\"precision\":\"%s\",\"views\":%d,\"repeats\":%d,"
           "\"calls\":[%d,1],\"bytes\":%zu,\"planBytes\":%zu,\"prep\":",
           TYPE,V,REPEATS,ROWS*6,sizeof expected,sizeof original);
    series(prep);
    printf(",\"times\":[");
    series(times[0]); putchar(','); series(times[1]);
    puts("]}");
    return 0;
}
