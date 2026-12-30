/* Native, single-threaded, warm 32-sample calls. Conversion and reseeding
   are outside the timed interval. Check every output after every pair. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "wave.h"
#include "centered.h"

typedef uint32_t U;
typedef int32_t I;
enum { Z=8388608, N=32, TILES=64, CALLS=131072, PAIRS=40 };
static U p[TILES][N], u[TILES][N], r[TILES][N+2], d[TILES][N], w[TILES][N];
static I sp[TILES][N], su[TILES][N], sr[TILES][N+2], sd[TILES][N];

static uint64_t ticks(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec*UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static U sample(U *seed, I *signed_word, int quiet) {
    *seed = *seed * 1664525u + 1013904223u;
    U x = quiet ? Z : *seed >> 8;
    *signed_word = (I)x-Z;
    return x;
}

static void reset(int quiet, U seed) {
    for (U j=0;j<TILES;++j) {
        for (U k=0;k<N+2;++k) r[j][k]=sample(&seed, &sr[j][k], quiet);
        for (U k=0;k<N;++k) {
            p[j][k]=sample(&seed,&sp[j][k],quiet);
            u[j][k]=sample(&seed,&su[j][k],quiet);
            d[j][k]=sample(&seed,&sd[j][k],quiet);
            w[j][k]=quiet ? 0u : (seed>>28)==0;
        }
    }
}

static uint64_t measure(int centered) {
    uint64_t start=ticks();
    if (centered) {
        for (U i=0;i<CALLS;++i) {
            U j=i%TILES;
            propagate(sp[j],su[j],sr[j],sd[j],w[j]);
        }
    } else {
        for (U i=0;i<CALLS;++i) {
            U j=i%TILES;
            advance(p[j],u[j],r[j],d[j],w[j]);
        }
    }
    return ticks()-start;
}

static int order(const void *p, const void *q) {
    uint64_t a=*(const uint64_t*)p, b=*(const uint64_t*)q;
    return (a>b)-(a<b);
}

int main(void) {
    for (int quiet=0;quiet<=1;++quiet) {
        uint64_t times[2][PAIRS];
        for (int n=-4;n<PAIRS;++n) {
            reset(quiet,(U)(n+1489));
            int first=(n+4)%2;
            uint64_t a=measure(first);
            uint64_t b=measure(!first);
            for (U j=0;j<TILES;++j) for (U k=0;k<N;++k) {
                if (sp[j][k]<-Z || sp[j][k]>=Z || (U)(sp[j][k]+Z)!=p[j][k]) return 2;
            }
            if (n>=0) {
                times[first][n]=a;
                times[!first][n]=b;
            }
        }
        for (int version=0;version<2;++version) {
            uint64_t *a=times[version];
            printf("%s %s totals_ns",quiet?"silent":"varied",version?"signed":"offset");
            for (int n=0;n<PAIRS;++n) printf(" %" PRIu64,a[n]);
            qsort(a,PAIRS,sizeof(a[0]),order);
            printf("\n%d calls per sample, %d pairs, median %.3f ns/tile p95 %.3f ns/tile\n",
                   CALLS,PAIRS,(a[19]+a[20])/(2.0*CALLS),(double)a[37]/CALLS);
        }
    }
    return 0;
}
