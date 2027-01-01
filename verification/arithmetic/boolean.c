#include "flags.h"

int test_abi(void) {
    if (!Aid_const_ON || Aid_const_OFF) return __LINE__;
    for (uint32_t k = 0; k < 65536; ++k) {
        _Bool a = (k & 1u) != 0;
        _Bool b = (k & 2u) != 0;
        uint32_t other = UINT32_MAX - k;
        if (toggle(a) != !a) return __LINE__;
        if (same(a, b) != (a == b)) return __LINE__;
        if (classify(k) != (k < 4u) || classify(other)) return __LINE__;
        if (choose(a, k, other) != (a ? k : other)) return __LINE__;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
