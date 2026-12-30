/* Validate each native result against the Wasm output for the same 96 spectra. */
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
enum {N=512,VIEWS=96,REPEATS=8,SAMPLES=40};
static _Alignas(64) Aid_Complex src[VIEWS][N], known[VIEWS][N], dst[2][VIEWS][N];
static _Alignas(64) Aid_Rotation table[N/2+1];
static Real params[VIEWS+2];
static unsigned reverse[N];

static void scalar(Aid_Complex out[VIEWS][N]) {
    for(unsigned i=0;i<VIEWS;++i) {
        for(unsigned j=0;j<N;++j) {
            unsigned k=j<N-j? j:N-j;
            if(ramp(&src[i][j&~63u],j,table[k].cosine,params[VIEWS+1],params[i],params[VIEWS],
                    &out[i][reverse[j]])!=0) abort();
        }
    }
}
static void grouped(Aid_Complex out[VIEWS][N]) {
    for(unsigned i=0;i<VIEWS;++i) {
        if(filter_spectrum(src[i],table,params[VIEWS+1],params[i],params[VIEWS],out[i])) abort();
    }
}

static uint64_t stamp(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return UINT64_C(1000000000)*(uint64_t)t.tv_sec+(uint64_t)t.tv_nsec;
}
int main(int argc,char **argv) {
    if(argc!=2) return 1;
    FILE *f=fopen(argv[1],"rb");
    if(!f || fread(src,sizeof src,1,f)!=1 || fread(table,sizeof table,1,f)!=1
       || fread(params,sizeof params,1,f)!=1 || fread(known,sizeof known,1,f)!=1 || fgetc(f)!=EOF)
        return 2;
    fclose(f);
    for(unsigned j=1;j<N;++j) reverse[j]=reverse[j/2]/2+(j%2)*(N/2);
    double times[2][SAMPLES];
    for(unsigned sample=0;sample<SAMPLES+8;++sample) {
        for(unsigned j=0;j<2;++j) {
            unsigned mode=(sample&1)^j;
            unsigned slot=mode^((sample/2)&1);
            void (*fn)(Aid_Complex [VIEWS][N])=mode?grouped:scalar;
            uint64_t t=stamp();
            for(unsigned k=0;k<REPEATS;++k) fn(dst[slot]);
            uint64_t delta=stamp()-t;
            if(memcmp(dst[slot],known,sizeof known)) return 3;
            if(sample>=8) times[mode][sample-8]=delta/(1000.0*REPEATS);
        }
    }
    printf("{\"profile\":\"native\",\"precision\":\"%s\",\"views\":%d,\"repeats\":%d,\"bytes\":%zu,\"times\":[",
        TYPE,VIEWS,REPEATS,sizeof known);
    for(unsigned mode=0;mode<2;++mode) {
        printf("%s[",mode?",":"");
        for(unsigned i=0;i<SAMPLES;++i) printf("%s%.6f",i?",":"",times[mode][i]);
        printf("]");
    }
    puts("]}");
    return 0;
}
