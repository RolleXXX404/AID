/* One local object. Three schedules start with the same third-step inputs.
 * Copying fixtures, validation, profiling and rendering are not timed. */
#define _POSIX_C_SOURCE 200809L
#include "module.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>

#ifdef SINGLE
typedef float Real;
#define TYPE "f32"
#else
typedef double Real;
#define TYPE "f64"
#endif
enum {N=192, D=512, V=96, M=N*N, R=V*N, L=D*V, SAMPLES=40};
static _Alignas(64) Aid_SolverWork w, seed;
static Aid_SolverState state, initial, target;
static _Alignas(64) Real image[M], start[M], expected_x[M], expected_p[M], expected_g[M],
                         expected_r[L], expected_q[L];

static uint64_t stamp(void) {
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static double norm(const Real *v,unsigned length) {
    double acc=0;
    for(unsigned i=0;i<length;i+=64) acc=energy(v+i,acc);
    return acc;
}
static double scale(double n,double d) {
    Aid_Step factor={0};
    if(ratio(n,d,&factor)) abort();
    return factor.factor;
}

static void turn(const Real *x,Real *dst) {
    for(unsigned i=0;i<N;++i)
        for(unsigned j=0;j<N;++j) dst[j*N+i]=x[i*N+j];
}

static void strips(void) {
    memset(w.q,0,L*sizeof(Real));
    turn(w.p,w.planes);
    for(unsigned v=0;v<V;++v) {
        const Real *plane=w.rays[v*N].vertical?w.planes:w.p;
        for(unsigned j=0;j<N;++j) {
            Aid_Ray a=w.rays[v*N+j];
            for(unsigned k=0;k<N;k+=32)
                project(plane+j*N+k,w.q+v*D+a.base+k,a.weight);
        }
    }
}

static void solve(int grouped) {
    if(grouped) {
        if(forward(w.p,w.q,w.rays,V,w.planes)) abort();
    } else strips();
    double a=scale(state.gamma,norm(w.q,L));
    for(unsigned k=0;k<M;k+=64) axpy(image+k,w.p+k,a);
    for(unsigned k=0;k<L;k+=64) axpy(w.r+k,w.q+k,-a);
    memset(w.g,0,sizeof w.g);
    memset(w.planes,0,M*sizeof(Real));
    for(unsigned v=0;v<V;++v) {
        Real *plane=w.rays[v*N].vertical?w.planes:w.g;
        for(unsigned j=0;j<N;++j) {
            Aid_Ray s=w.rays[v*N+j];
            for(unsigned k=0;k<N;k+=32)
                back(w.r+v*D+s.base+k,plane+j*N+k,s.weight);
        }
    }
    turn(w.planes,w.candidate);
    for(unsigned k=0;k<M;k+=64) axpy(w.g+k,w.candidate+k,1);
    double next=norm(w.g,M);
    double b=scale(next,state.gamma);
    for(unsigned k=0;k<M;k+=64) direction(w.p+k,w.g+k,b);
    ++state.iteration;
    state.converged=next<=state.initial*state.goal;
    state.gamma=next;
}

static int match(unsigned mode) {
    if(state.iteration!=target.iteration || state.gamma!=target.gamma ||
       state.converged!=target.converged || state.initial!=target.initial ||
       state.goal!=target.goal || state.views!=V) return 0;
    if(mode==2 && (state.alpha!=target.alpha || state.beta!=target.beta ||
       state.projected_energy!=target.projected_energy || state.residual!=target.residual)) return 0;
    return memcmp(image,expected_x,sizeof image)==0 && memcmp(w.p,expected_p,sizeof expected_p)==0 &&
           memcmp(w.g,expected_g,sizeof expected_g)==0 && memcmp(w.r,expected_r,sizeof expected_r)==0 &&
           memcmp(w.q,expected_q,sizeof expected_q)==0 && memcmp(w.rays,seed.rays,sizeof w.rays)==0;
}

static int load(const char *path) {
    FILE *f=fopen(path,"rb");
    if(!f) return 0;
    int valid=fread(&initial,sizeof initial,1,f)==1 && fread(start,sizeof start,1,f)==1 &&
        fread(seed.rays,sizeof(Aid_Ray),R,f)==R && fread(seed.p,sizeof seed.p,1,f)==1 &&
        fread(seed.r,sizeof(Real),L,f)==L && fread(&target,sizeof target,1,f)==1 &&
        fread(expected_x,sizeof expected_x,1,f)==1 && fread(expected_p,sizeof expected_p,1,f)==1 &&
        fread(expected_g,sizeof expected_g,1,f)==1 && fread(expected_r,sizeof expected_r,1,f)==1 &&
        fread(expected_q,sizeof expected_q,1,f)==1 && fgetc(f)==EOF && !ferror(f);
    fclose(f);
    if(!valid || initial.views!=V || initial.iteration!=2 || target.iteration!=3) return 0;
    for(unsigned i=0;i<R;++i) {
        Aid_Ray ray=seed.rays[i];
        if(!(ray.weight>=0 && ray.weight<1) || ray.vertical>1 || ray.base>=320 ||
            ray.vertical!=seed.rays[i-i%N].vertical) return 0;
    }
    return 1;
}

int main(int argc,char **argv) {
    if(argc!=2 || !load(argv[1])) return 1;
    const unsigned order[6][3]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0},{1,0,2}};
    double times[3][SAMPLES];
    for(unsigned trial=0;trial<SAMPLES+8;++trial) {
        for(unsigned i=0;i<3;++i) {
            unsigned mode=order[trial%6][i];
            memcpy(&w,&seed,sizeof w);
            memcpy(image,start,sizeof image);
            state=initial;
            uint64_t begin=stamp();
            if(mode==2) {
                if(advance(&state,image,&w)!=Aid_SolverCode_Ok) return 2;
            } else solve(mode);
            uint64_t elapsed=stamp()-begin;
            if(trial>=8) times[mode][trial-8]=elapsed/1000.0;
            if(!match(mode) || sqrt(norm(w.r,L))!=target.residual) return 3;
        }
    }
    const unsigned blocks=R*(N/32);
    const unsigned common=blocks+4*(M/64)+2*(L/64)+2;
    printf("{\"profile\":\"native\",\"precision\":\"%s\",\"views\":96,\"iteration\":3,"
           "\"stateBytes\":%zu,\"workBytes\":%zu,\"calls\":[%u,%u,1],"
           "\"modes\":[\"strips\",\"forward\",\"advance\"],\"times\":[",
           TYPE,sizeof state,sizeof w,common+blocks,common+1);
    for(unsigned mode=0;mode<3;++mode) {
        printf("%s[",mode?",":"");
        for(unsigned i=0;i<SAMPLES;++i) printf("%s%.6f",i?",":"",times[mode][i]);
        printf("]");
    }
    puts("]}");
    return 0;
}
