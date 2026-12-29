/* Independent integer reference for the six matrix fixtures.
   Keep the same C oracle with and without a C library. */
#include <stdint.h>
typedef uint32_t W;
typedef uint64_t D;
#ifdef __wasm__
extern W transform(const W *, const W *, W *);
extern W matmul(const W *, const W *, W *);
extern W transpose(const D *, D *);
extern W extrema(const D *, D *, D *, D *);
extern W elementwise(const W *, const W *, W *);
extern W minimum(const W *, const W *, W *);
#else
#include "transform.h"
#include "matmul.h"
#include "transpose.h"
#include "extrema.h"
#include "elementwise.h"
#include "minimum.h"
#endif

static W state = 0x19980612;
static W next(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}
static D wide(void) {
    D hi = next();
    return (hi << 32) | next();
}

#define CHECK(test) do { if (!(test)) return __LINE__; } while (0)
#define SEED 0xa5cc0101U

static int dots(unsigned trial) {
    W a[16], b[16], y[17], x[16], saved[16];
    for (unsigned i = 0; i < 16; ++i) {
        a[i] = trial ? next() & 255 : 255;
        b[i] = trial ? next() & 255 : 255;
    }
    if ((trial & 3) == 1) a[(trial >> 2) & 15] = trial & 64 ? 256 : UINT32_MAX;
    if ((trial & 3) == 2) b[(trial >> 2) & 15] = trial & 64 ? 256 : UINT32_MAX;
    W fail3 = 0, fail4 = 0, fail_alias = 0;
    for (unsigned i = 0; i < 16; ++i) {
        x[i] = a[i];
        saved[i] = b[i];
        fail3 |= (i < 3 && a[i] > 255) || (i < 9 && b[i] > 255);
        fail4 |= a[i] > 255 || b[i] > 255;
        fail_alias |= a[i] > 255;
        y[i] = SEED;
    }
    y[16] = SEED;
    CHECK(transform(a,b,y) == fail3);
    for (unsigned j = 0; j < 17; ++j) {
        W want = SEED;
        if (!fail3 && j < 3) want = a[0]*b[j]+a[1]*b[3+j]+a[2]*b[6+j];
        CHECK(y[j] == want);
        y[j] = SEED;
    }
    for (unsigned alias = 0; alias < 2; ++alias) {
        const W *right = alias ? a : b;
        W bad = alias ? fail_alias : fail4;
        CHECK(matmul(a,right,y) == bad);
        for (unsigned i = 0; i < 4; ++i) for (unsigned j = 0; j < 4; ++j) {
            W want = SEED;
            if (!bad) {
                want = 0;
                for (unsigned k = 0; k < 4; ++k)
                    want += a[4*i+k] * right[4*k+j];
            }
            CHECK(y[4*i+j] == want);
            y[4*i+j] = SEED;
        }
        CHECK(y[16] == SEED);
    }
    for (unsigned i = 0; i < 16; ++i) CHECK(a[i] == x[i] && b[i] == saved[i]);
    return 0;
}

static int lanes(unsigned trial) {
    W a[16], b[16], y[17];
    for (unsigned i = 0; i < 16; ++i) {
        a[i] = next();
        b[i] = trial & 1 ? next() : a[i];
        y[i] = SEED;
    }
    y[16] = SEED;
    CHECK(minimum(a,b,y) == 0);
    for (unsigned i = 0; i < 16; ++i) {
        CHECK(y[i] == (a[i] <= b[i] ? a[i] : b[i]));
        y[i] = SEED;
        a[i] &= 255;
        b[i] = 1 + b[i] % 255;
    }
    if (trial & 1) a[(trial >> 3) & 7] = 256;
    if (trial & 2) b[(trial >> 3) & 7] = (trial & 4) ? 256 : 0;
    W status = trial & 1 ? 1 : trial & 2 ? 2 : 0;
    CHECK(elementwise(a,b,y) == status);
    for (unsigned i = 0; i < 17; ++i)
        CHECK(y[i] == (status || i >= 8 ? SEED : (a[i]+1)*(b[i]-1)));
    return 0;
}

static int rows(unsigned trial) {
    D data[12], tr[7], lo[4], hi[4], sum[4];
    for (unsigned i = 0; i < 12; ++i) data[i] = wide();
    tr[6] = SEED;
    CHECK(transpose(data,tr) == 0);
    for (unsigned i = 0; i < 6; ++i) CHECK(tr[i] == data[(i % 2)*3+i/2]);
    CHECK(tr[6] == SEED);
    for (unsigned i = 0; i < 12; ++i) data[i] = trial ? data[i] >> 2 : UINT64_MAX >> 2;
    if (trial & 1) data[(trial >> 1) % 12] = (UINT64_MAX >> 2)+1;
    for (unsigned i = 0; i < 4; ++i) lo[i] = hi[i] = sum[i] = SEED;
    CHECK(extrema(data,lo,hi,sum) == (trial & 1 ? 2 : 0));
    for (unsigned i = 0; i < 4; ++i) {
        D minimum_word = SEED, maximum_word = SEED, total = SEED;
        if (!(trial & 1) && i < 3) {
            maximum_word = total = 0;
            minimum_word = UINT64_MAX;
            for (unsigned j = 0; j < 4; ++j) {
                D v = data[i*4+j];
                if (v < minimum_word) minimum_word = v;
                if (v > maximum_word) maximum_word = v;
                total += v;
            }
        }
        CHECK(lo[i] == minimum_word && hi[i] == maximum_word && sum[i] == total);
    }
    return 0;
}

int test_cases(void) {
    W x[3] = {10,20,30}, w[9] = {0,0,1,1,0,0,0,1,0}, out[3] = {0};
    CHECK(!transform(x,w,out) && out[0]==20 && out[1]==30 && out[2]==10);
    for (unsigned k = 0; k < 1024; ++k) {
        int failure = dots(k);
        if (!failure) failure = lanes(k);
        if (!failure) failure = rows(k);
        if (failure) return failure;
    }
    return 0;
}
#ifndef __wasm__
int main(void) { return test_cases(); }
#endif
