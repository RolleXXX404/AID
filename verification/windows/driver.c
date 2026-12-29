/* Independent row/column oracle. Inputs use different bases and pitches.
   The final candidate ends at the very last word of the backing array. */
#if defined(__linux__) && __STDC_HOSTED__
#define _GNU_SOURCE
#include <sys/mman.h>
#include <unistd.h>
#endif
#include <stdint.h>
#include <stddef.h>

#ifdef __wasm32__
extern uint32_t aid_window_compare(const uint32_t *, const uint32_t *, size_t, size_t);
extern uint32_t aid_window_sample(const uint32_t *, uint32_t *, size_t);
extern uint64_t aid_window_select_word(uint64_t, const uint64_t *, size_t);
#else
#include "entrypoints.h"
#endif

#define VERIFY(t) do { if (!(t)) return __LINE__; } while (0)

#if defined(__linux__) && __STDC_HOSTED__
/* Alternate accessible and inaccessible pages. One loan begins immediately
   after a guard and the other ends immediately before a guard in every row.
   The gaps are outside the logical loan, so this test uses the raw entry. */
static int protected_rows(void) {
    long page = sysconf(_SC_PAGESIZE);
    VERIFY(page > 256 && page % 8 == 0);
    size_t size = (size_t)page;
    size_t pitch = 2*size/sizeof(uint32_t);
    void *region = mmap(NULL, 17*size, PROT_NONE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    VERIFY(region != MAP_FAILED);
    uint32_t *a = (uint32_t *)((char *)region+size);
    uint32_t *b = a + pitch/2 - 8;
    for (unsigned r = 0; r < 8; ++r) {
        VERIFY(!mprotect(a+r*pitch, size, PROT_READ | PROT_WRITE));
        for (unsigned c = 0; c < 8; ++c)
            a[r*pitch+c] = b[r*pitch+c] = r*8+c+1;
        VERIFY(!mprotect(a+r*pitch, size, PROT_READ));
    }
    uint32_t out[64];
    VERIFY(aid_window_compare(a, b, pitch, pitch) == 0);
    VERIFY(aid_window_sample(b, out, pitch) == 0);
    for (unsigned i = 0; i < 64; ++i) VERIFY(out[i] == i+1);
    VERIFY(!munmap(region, 17*size));
    return 0;
}
#endif

int test_cases(void) {
#if defined(__linux__) && __STDC_HOSTED__
    VERIFY(protected_rows() == 0);
#endif
    uint32_t left[256], right[256], out[66];
    uint64_t wide[48];
    for (unsigned r = 0; r < 1024; ++r) {
        size_t a = 8 + r % 21, b = 8 + (r * 7) % 23, c = 4 + r % 29;
        uint32_t *x = left + 256 - 7*a - 8, *y = right + 256 - 7*b - 8;
        uint64_t *z = wide + 48 - c - 4;
        for (unsigned i = 0; i < 256; ++i) {
            left[i] = 0xaffe0000u + i;
            right[i] = 0xbaad0000u + i;
        }
        for (unsigned i = 0; i < 48; ++i)
            wide[i] = UINT64_MAX - ((uint64_t)i << 34) - r;
        uint32_t delta = (r & 64) ? 0u : (1u << (r % 32));
        for (unsigned j = 0; j < 8; ++j)
            for (unsigned k = 0; k < 8; ++k) {
                unsigned i = j*8 + k;
                x[j*a+k] = r * 25277137u + i*318171u;
                y[j*b+k] = x[j*a+k] ^ (i == r % 64 ? delta : 0u);
            }
        for (unsigned i = 0; i < 66; ++i) out[i] = 0xfeedfaceu;
        VERIFY(aid_window_compare(x, y, a, b) == delta);
        VERIFY(aid_window_compare(y, y, b, b) == 0);
        VERIFY(aid_window_sample(y, out + 1, b) == 0);
        VERIFY(out[0] == 0xfeedfaceu && out[65] == 0xfeedfaceu);
        for (unsigned i = 0; i < 64; ++i)
            VERIFY(out[i+1] == y[(i/8)*b + i%8]);
        for (unsigned i = 0; i < 8; ++i)
            VERIFY(aid_window_select_word(i, z, c) == z[(i/4)*c + i%4]);
        VERIFY(aid_window_select_word(8, z, c) == 0);
        VERIFY(aid_window_select_word((UINT64_C(1)<<32) + 1, z, c) == 0);
        VERIFY(aid_window_select_word(UINT64_MAX, z, c) == 0);
    }
    return 0;
}
#ifndef __wasm32__
int main(void) { return test_cases(); }
#endif
