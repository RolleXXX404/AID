/* Time whole calls to four immutable AID objects in every permutation.
   All numeric inputs and outputs are checked outside the timed interval. */
#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint32_t W;
typedef W (*kernel)(const W *, const W *, W *);
#define DECLARE(tag) \
    extern W tag##_matmul(const W *, const W *, W *); \
    extern W tag##_transform(const W *, const W *, W *)
DECLARE(a);
DECLARE(b);
DECLARE(c);
DECLARE(d);

static kernel const kernels[2][4] = {
    {a_transform,b_transform,c_transform,d_transform},
    {a_matmul,b_matmul,c_matmul,d_matmul},
};
#if defined(EXTENT)
enum { Dot = EXTENT, Product = EXTENT, Stride = EXTENT*EXTENT > 16 ? EXTENT*EXTENT : 16 };
#else
enum { Dot = 3, Product = 4, Stride = 16 };
#endif
static _Alignas(64) W lhs[64][Stride], rhs[64][Stride], out[64][Stride], answer[64][Stride];
static W seed = 0x18471;

static W random_byte(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed & 255;
}

static uint64_t ticks(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}

static void prepare(int which,int path) {
    int width = which ? Product : Dot;
    int rows = which ? Product : 1;
    for (int i=0; i<64; ++i) {
        for (int j=0; j<Stride; ++j) {
            lhs[i][j]=random_byte();
            rhs[i][j]=random_byte();
            answer[i][j]=0x12340000u+j;
        }
        if (path==1) lhs[i][0]=256;
        if (path==2) rhs[i][width*width-1]=256;
        if (path) continue;
        for (int r=0; r<rows; ++r) for (int col=0; col<width; ++col) {
            W value=0;
            for (int k=0; k<width; ++k)
                value+=lhs[i][r*width+k]*rhs[i][k*width+col];
            answer[i][r*width+col]=value;
        }
    }
}

static uint64_t measure(kernel fn,int path) {
    for (int i=0; i<64; ++i)
        for (int j=0; j<Stride; ++j) out[i][j]=0x12340000u+j;
    unsigned errors=0;
    uint64_t start=ticks();
    for (int i=0; i<REPS; ++i) {
        int j=i&63;
        errors+=fn(lhs[j],rhs[j],out[j]);
    }
    uint64_t elapsed=ticks()-start;
    assert(errors==(path?REPS:0));
    assert(!memcmp(out,answer,sizeof out));
    return elapsed;
}

int main(void) {
    for (int which=0; which<2; ++which) for (int path=0; path<3; ++path) {
        prepare(which,path);
        for (int i=0; i<4; ++i) measure(kernels[which][i],path);
        unsigned round=0;
        for (int rep=0; rep<SETS; ++rep) for (int i=0; i<4; ++i)
        for (int j=0; j<4; ++j) for (int k=0; k<4; ++k) {
            if (i==j || i==k || j==k) continue;
            const int order[]={i,j,k,6-i-j-k};
            uint64_t ns[4];
            for (int p=0; p<4; ++p) {
                int v=order[p];
                ns[v]=measure(kernels[which][v],path);
            }
            printf("%d %d %u",which,path,round++);
            for (int v=0; v<4; ++v) printf(" %" PRIu64,ns[v]);
            putchar('\n');
        }
    }
}
