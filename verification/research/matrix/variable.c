/* One checked adapter and two checked matrix objects per word width.
   The caller owns the buffers, their lengths are passed in words. */
#include "surfaces.h"

static uint64_t random_word(void) {
    static uint64_t state = UINT64_C(0x7288dfe0613b54a3);
    state ^= state << 7;
    state ^= state >> 9;
    return state;
}

static int fits(const void *src, size_t count, size_t width, size_t height,
                size_t pitch, size_t x, size_t y, const void *dst, size_t output, size_t bytes) {
    uintptr_t a = (uintptr_t)src, b = (uintptr_t)dst;
    if (!src || !dst || a % bytes || b % bytes || output < 64 ||
        count > PTRDIFF_MAX / bytes || width < 8 || height < 8 || pitch < width ||
        x > width - 8 || y > height - 8 || count < width ||
        height - 1 > (count - width) / pitch)
        return 0;
    /* Subtraction on ordered pointers represented as unsigned addresses
       avoids wrapping an exclusive end at the top of the address space. */
    if (count * bytes - 1 > UINTPTR_MAX - a || 64 * bytes - 1 > UINTPTR_MAX - b)
        return 0;
    return a < b ? b - a >= count * bytes : a - b >= 64 * bytes;
}

#define CHECK(c) do { if (!(c)) return __LINE__; } while (0)
#define WIDTH_BITS 32
#include "surface_cases.inc"
#undef WIDTH_BITS
#define WIDTH_BITS 64
#include "surface_cases.inc"

int test_cases(void) {
    int code = trials32();
    return code ? code : trials64();
}

#ifndef __wasm32__
int main(void) {
    return test_cases();
}
#endif
