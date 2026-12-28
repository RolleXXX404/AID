/* A 64-field record. Compare every byte, including padding and adjacent canaries. */
#include "boundary.h"
#include <stddef.h>

_Static_assert(sizeof(Aid_Boundary) == 512 && _Alignof(Aid_Boundary) == 8,
               "64 alternating fields");
_Static_assert(offsetof(Aid_Boundary, f63) == LAST_OFFSET, "last field offset");

static int check_case(uint32_t commit, unsigned salt) {
    Aid_Boundary src;
    struct { uint64_t before; Aid_Boundary row; uint64_t after; } dst;
    unsigned char *in = (unsigned char *)&src;
    unsigned char *out = (unsigned char *)&dst.row;
    unsigned char copy[sizeof src];
    for (size_t i = 0; i < sizeof src; ++i) {
        in[i] = (unsigned char)(i*17u + (i>>8) + salt);
        out[i] = 0xa5;
    }
    /* Force every nominal field to a member of its declared domain. */
    initialize_variants(&src, salt);
    for (size_t i = 0; i < sizeof src; ++i) copy[i] = in[i];
    dst.before = UINT64_MAX;
    dst.after = 0x1122334455667788ull;
    _Atomic uint32_t head = UINT32_MAX;
    _Atomic uint32_t tail = 123;
    Aid_Result actual = copy_record(&src, &head, 0, &dst.row, &tail, 124, commit);
    if (!Aid_valid_Result(actual) || actual != (commit ? UINT64_MAX : 0)) return 1;
    if (head != (commit ? 0u : UINT32_MAX) || tail != (commit ? 124u : 123u)) return 2;
    if (dst.before != UINT64_MAX || dst.after != 0x1122334455667788ull) return 3;
    for (size_t i = 0; i < sizeof src; ++i) {
        const size_t byte = i % 16;
        const int padding = byte >= PAD_OFFSET && byte < PAD_OFFSET+4;
        const unsigned char expected = commit ? (padding ? 0 : copy[i]) : 0xa5;
        if (in[i] != copy[i] || out[i] != expected) return 4;
    }
    return 0;
}

int main(void) {
    for (unsigned salt = 0; salt < 8; ++salt)
        for (unsigned commit = 0; commit < 2; ++commit) {
            int result = check_case(commit ? UINT32_MAX : 0, salt);
            if (result) return result;
        }
    return 0;
}
