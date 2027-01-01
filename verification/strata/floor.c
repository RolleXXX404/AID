/* Independent board oracle. Only the intentional one-row omission may differ. */
#include "floor.h"

static uint32_t wall(uint32_t cell, uint32_t layout) {
    if (cell >= 768 || layout > 2) return 1;
    uint32_t x = cell % 32, y = cell / 32;
    if (layout == 1) return 0;
    if (layout == 2) return (y == 6 || y == 11 || y == 17) && (x + y) % 8 >= 2;
    return 3 <= x && x <= 28 && (x + 1) % 4 < 2 &&
           4 <= y && y <= 19 && y != 9 && y != 14;
}

int test_abi(void) {
    const uint32_t layouts[] = {0, 1, 2, 3, 0x80000000u, UINT32_MAX};
    const uint32_t outside[] = {768, 769, 1024, 0x80000000u, UINT32_MAX};
    unsigned calls = 0, differences = 0;
    for (unsigned i = 0; i < 768 + sizeof outside / sizeof outside[0]; ++i) {
        uint32_t cell = i < 768 ? i : outside[i - 768];
        for (unsigned j = 0; j < sizeof layouts / sizeof layouts[0]; ++j) {
            uint32_t layout = layouts[j];
            uint32_t want = wall(cell, layout);
            uint32_t got = str_wall(cell, layout);
            ++calls;
            if (got != want) {
                if (!MISSING_ROW || layout != 0 || cell / 32 != 8 || want != 1 || got != 0)
                    return __LINE__;
                ++differences;
            }
        }
    }
    if (calls != 4638 || differences != (MISSING_ROW ? 14u : 0u)) return __LINE__;
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
