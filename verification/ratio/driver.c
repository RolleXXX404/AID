/* Independent exact results come from Python integers. The target needs
   only native unsigned words and operations on the supplied tables. */
#include <stdint.h>
#ifdef __wasm32__
extern uint32_t aidm_5_ratio_6_muldiv(uint64_t *, uint64_t, uint64_t, uint64_t);
extern uint32_t nanoseconds(uint64_t *, uint64_t, uint64_t);
#else
#include "module.h"
#endif
#include "vectors.h"

int test_cases(void) {
    for (unsigned i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        const uint64_t *v = vectors[i];
        uint64_t row[3] = {UINT64_MAX-i, SENTINEL, i};
        uint32_t code = aidm_5_ratio_6_muldiv(row+1, v[0], v[1], v[2]);
        if (code != v[3] || row[1] != v[4]) return 1;
        if (row[0] != UINT64_MAX-i || row[2] != i) return 2;
        row[1] = SENTINEL;
        code = nanoseconds(row+1, v[0], v[2]);
        if (code != v[5] || row[1] != v[6]) return 3;
        if (row[0] != UINT64_MAX-i || row[2] != i) return 4;
    }
    return 0;
}
#ifndef __wasm32__
int main(void) {
    return test_cases();
}
#endif
