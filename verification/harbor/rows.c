/* Independent C11 caller for the pinned 4,801 input rows. The C layout,
 * the selected procedure and all twelve output words are checked here. */
#include "module.h"
#include "rows.h"

_Static_assert(sizeof(Aid_Pier) == 9 * sizeof(uint32_t), "unexpected state size");

int test_abi(void) {
    /* With no delayed tickets the last phase of the last command costs
     * exactly one step. Zero denotes an out-of-range pair of cursors. */
    const uint32_t probes[] = {0, 1, 2, 3, 4, 5, 6, 0x80000000u, UINT32_MAX};
    const Aid_Pier last = {.head=4, .tail=3, .phase=Aid_const_SENT};
    for (unsigned a = 0; a < 9; ++a)
    for (unsigned b = 0; b < 9; ++b) {
        Aid_Pier p = {.head=probes[a], .tail=probes[b], .phase=Aid_const_SENT};
        int valid = p.head >= 1 && p.head <= 4 && p.tail >= 1 && p.tail <= 3;
        int final = p.head == 4 && p.tail == 3;
        if (progress(&last, pilot(&last), &p) != (uint32_t)valid) return __LINE__;
        if (progress(&p, pilot(&p), &last) != (uint32_t)(!valid || final)) return __LINE__;
    }
    for (unsigned i = 0; i < 4801; ++i) {
        const uint32_t *p = inputs + 12 * i;
        const uint32_t *q = outputs + 12 * i;
        Aid_Pier s;
        __builtin_memcpy(&s, p, sizeof s);
        const Aid_Pier before = s;
        uint32_t result;
        switch (p[10]) {
            case 0: result = operate(&s, p[9]); break;
            case 1: result = gap(&s, p[9]); break;
            case 2: result = blind(&s, p[9]); break;
            default: return __LINE__;
        }
        uint32_t words[9];
        __builtin_memcpy(words, &s, sizeof words);
        for (unsigned k = 0; k < 9; ++k)
            if (words[k] != q[k]) return __LINE__;
        if (result != q[9] || inventory(&s) != q[10] || pilot(&s) != q[11])
            return __LINE__;
        if (p[10] == 0 && !result && progress(&before, p[9], &s)) return __LINE__;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
