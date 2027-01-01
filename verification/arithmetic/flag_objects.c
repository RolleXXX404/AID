/* Each pair comes from separate LLVM modules and object files, with LTO off. */
#include "arguments.h"

typedef uint32_t FlagTest(uint32_t, uint32_t, _Bool, const uint32_t *);
/* Require the generated declaration and the client signature to agree. */
extern FlagTest f;

struct Trial {
    FlagTest *control, *candidate;
    uint32_t results[98];
};
#include "trials.inc"

int test_abi(void) {
    const uint32_t inputs[] = {0, 1, 2, 3, 4, 8, UINT32_MAX};
    const uint32_t table[] = {0, 1, 3, 7};
    for (unsigned i = 0; i < sizeof trials / sizeof trials[0]; i++) {
        const struct Trial *t = &trials[i];
        unsigned next = 0;
        for (unsigned a = 0; a < 7; a++)
            for (unsigned b = 0; b < 7; b++)
                for (unsigned flag = 0; flag < 2; flag++) {
                    uint32_t x = inputs[a], y = inputs[b];
                    uint32_t want = t->results[next++];
                    if (t->control(x, y, flag, table) != want) return __LINE__;
                    if (t->candidate(x, y, flag, table) != want) return __LINE__;
                }
        if (next != 98) return __LINE__;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
