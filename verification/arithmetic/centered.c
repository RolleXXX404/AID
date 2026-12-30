/* Compare every lane of the signed and offset implementations to a third
   calculation. All signed intermediates here have magnitude below 2^27. */
#include "wave.h"
#include "centered.h"

typedef uint32_t U;
typedef int32_t I;
enum { Z = 8388608, MASK24 = 16777215, N = 32 };

static I decode(U word) { return (I)(word & MASK24) - Z; }

static I clip(I x) {
    return x < -Z ? -Z : x >= Z ? Z-1 : x;
}

static I nearest(I x, I divisor) {
    I q = x / divisor, r = x % divisor;
    I twice = 2 * (r < 0 ? -r : r);
    if (twice > divisor || (twice == divisor && q % 2 != 0)) q += x < 0 ? -1 : 1;
    return q;
}

static int match_tile(U *past, const U *up, const U *row, const U *down, const U *wall) {
    I p[N], n[N], r[N+2], s[N], reference[N];
    for (U i=0; i<N+2; ++i) r[i] = decode(row[i]);
    for (U i=0; i<N; ++i) {
        p[i] = decode(past[i]);
        n[i] = decode(up[i]);
        s[i] = decode(down[i]);
        I total = 4*r[i+1] + r[i] + r[i+2] + n[i] + s[i];
        reference[i] = wall[i] ? 0 : clip(nearest(total, 4) - p[i]);
    }
    if (propagate(p,n,r,s,wall) != N || advance(past,up,row,down,wall) != N) return 1;
    for (U i=0; i<N; ++i) {
        if (p[i] != reference[i] || past[i] != (U)(Z + reference[i])) return 2;
    }
    return 0;
}

static int match_edge(U a, U b, U c, U *result) {
    I x = decode(a), y = decode(b), z = decode(c);
    I reference = clip(nearest(x + 3*y - z, 3));
    *result = absorb(a,b,c);
    return boundary(x,y,z) != reference || *result != (U)(Z + reference);
}

#ifdef ECHO_REPLAY
/* Compile the external replay driver alone with advance and absorb redirected. */
U compare_tile(U *past, const U *up, const U *row, const U *down, const U *wall) {
    if (match_tile(past,up,row,down,wall)) __builtin_trap();
    return N;
}

U compare_edge(U a, U b, U c) {
    U result;
    if (match_edge(a,b,c,&result)) __builtin_trap();
    return result;
}
#else
static U random_word(U *seed) {
    *seed = 1664525u * *seed + 1013904223u;
    return *seed;
}

int test_abi(void) {
    U past[N], up[N], row[N+2], down[N], wall[N], result;
    const U values[] = {0, 1, Z-3, Z-2, Z-1, Z, Z+1, Z+2, Z+3, MASK24-1, MASK24, UINT32_MAX};
    const U count = sizeof(values)/sizeof(*values);
    for (U a=0; a<count; ++a) for (U b=0; b<count; ++b) {
        for (U c=0; c<count; ++c) {
            if (match_edge(values[a],values[b],values[c],&result)) return 3;
        }
        for (U i=0; i<N+2; ++i) row[i] = values[b];
        for (U i=0; i<N; ++i) {
            past[i] = values[a];
            up[i] = down[i] = values[b];
            wall[i] = i == N-1 ? UINT32_MAX : 0;
        }
        if (match_tile(past,up,row,down,wall)) return 4;
    }
    U seed=1241;
    for (U j=0; j<32768; ++j) {
        for (U i=0; i<N+2; ++i) row[i] = random_word(&seed);
        for (U i=0; i<N; ++i) {
            up[i] = random_word(&seed);
            down[i] = random_word(&seed);
            past[i] = random_word(&seed);
            wall[i] = (random_word(&seed) >> 29) == 0;
        }
        if (match_edge(up[0],down[0],past[0],&result)) return 5;
        if (match_tile(past,up,row,down,wall)) return 6;
    }
    return 0;
}

int main(void) { return test_abi(); }
#endif
