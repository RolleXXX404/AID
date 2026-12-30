/* Linux host check. Every row ends exactly where a PROT_NONE page begins. */
#define _GNU_SOURCE
#include "surfaces.h"
#include <sys/mman.h>
#include <unistd.h>

static int test(unsigned bytes) {
    long n = sysconf(_SC_PAGESIZE);
    if (n <= 0 || n % 8 != 0) return 1;
    size_t page = (size_t)n;
    unsigned char *p = mmap(NULL, 18 * page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 2;
    unsigned char *first = p + page - 8 * bytes;
    unsigned char *out = p + 17 * page - 64 * bytes;
    size_t pitch = 2 * page / bytes;
    for (unsigned r = 0; r < 8; ++r) {
        for (unsigned c = 0; c < 8; ++c) {
            unsigned char *addr = first + 2 * page * r + c * bytes;
            if (bytes == 4) *(uint32_t *)addr = 8 * r + c;
            else *(uint64_t *)addr = UINT64_MAX - 8 * r - c;
        }
        if (mprotect(p + 2 * r * page, page, PROT_READ)) return 3;
    }
    for (unsigned i = 1; i < 18; i += 2)
        if (mprotect(p + i * page, page, PROT_NONE)) return 4;
    if (bytes == 4) {
        if (aid_window_from_surface32((const uint32_t *)first, (uint32_t *)out, pitch)) return 5;
    } else {
        if (aid_window_from_surface64((const uint64_t *)first, (uint64_t *)out, pitch)) return 6;
    }
    for (unsigned i = 0; i < 64; ++i) {
        unsigned value = i / 8 + 8 * (i % 8);
        if (bytes == 4 && ((uint32_t *)out)[i] != value) return 7;
        if (bytes == 8 && ((uint64_t *)out)[i] != UINT64_MAX - value) return 8;
    }
    return munmap(p, 18 * page);
}

int main(void) {
    return test(4) || test(8);
}
