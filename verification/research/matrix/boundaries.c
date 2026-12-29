/* Linux host oracle. The matrix procedure itself receives no extra arguments.
   Each readable page has inaccessible neighbors on both sides. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "module.h"

#if WIDTH == 32
typedef uint32_t Word;
#elif WIDTH == 64
typedef uint64_t Word;
#else
#error "unsupported word size"
#endif

enum { A = ROWS * INNER, B = INNER * COLS, C = ROWS * COLS };

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "check failed at %d\n", __LINE__); exit(1); } } while (0)

static Word *edge(unsigned char *base, size_t page, size_t size, int right) {
    CHECK(size * sizeof(Word) <= page);
    return (Word *)(base + (right ? page-size*sizeof(Word) : 0));
}

int main(void) {
    long n = sysconf(_SC_PAGESIZE);
    CHECK(n >= 4096);
    size_t page = (size_t)n;
    unsigned char *map = mmap(NULL, 7*page, PROT_NONE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    CHECK(map != MAP_FAILED);
    unsigned char *left = map+page, *right = map+3*page, *dest = map+5*page;
    unsigned char *expected = malloc(page);
    CHECK(expected != NULL);
    unsigned calls=0;
    for (unsigned sides=0; sides<8; ++sides) {
        Word *a=edge(left,page,A,sides&1);
        Word *b=edge(right,page,B,sides&2);
        Word *c=edge(dest,page,C,sides&4);
        Word *ref=edge(expected,page,C,sides&4);
        for (int bad=-1; bad<A+B; ++bad) {
            CHECK(mprotect(left,page,PROT_READ|PROT_WRITE)==0);
            CHECK(mprotect(right,page,PROT_READ|PROT_WRITE)==0);
            CHECK(mprotect(dest,page,PROT_READ|PROT_WRITE)==0);
            for (int i=0; i<A; ++i) a[i]=(i*17+61)&255;
            for (int i=0; i<B; ++i) b[i]=(i*13+7)&255;
            memset(dest,0x5a,page);
            memcpy(expected,dest,page);
            if (bad>=0) {
                if (bad<A) a[bad]=256;
                else b[bad-A]=256;
                /* Any store, even one that restores the prior value, faults. */
                CHECK(mprotect(dest,page,PROT_READ)==0);
            } else {
                for (int r=0; r<ROWS; ++r) for (int col=0; col<COLS; ++col) {
                    uint64_t sum=0;
                    for (int k=0; k<INNER; ++k)
                        sum+=(uint64_t)a[r*INNER+k]*b[k*COLS+col];
                    ref[r*COLS+col]=(Word)sum;
                }
            }
            CHECK(mprotect(left,page,PROT_READ)==0);
            CHECK(mprotect(right,page,PROT_READ)==0);
            uint32_t result=matmul(a,b,c);
            CHECK(result==(uint32_t)(bad>=0));
            CHECK(memcmp(dest,expected,page)==0);
            ++calls;
        }
    }
    free(expected);
    CHECK(munmap(map,7*page)==0);
    printf("%u %zu\n",calls,page);
    return 0;
}
