/* Independent C11 caller for the pinned 4,801 input rows. The C layout,
 * the selected procedure and all twelve output words are checked here. */
#include "module.h"
#include "rows.h"

_Static_assert(sizeof(Aid_Pier) == 9 * sizeof(uint32_t), "unexpected state size");

int test_abi(void) {
    for (unsigned i = 0; i < 4801; ++i) {
        const uint32_t *p = inputs + 12 * i;
        const uint32_t *q = outputs + 12 * i;
        Aid_Pier s;
        __builtin_memcpy(&s, p, sizeof s);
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
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
