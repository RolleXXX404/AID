/* Independent integer construction of every ordered pair of cells. */
#include "components.h"

static _Alignas(64) float scratch[4];

int test_abi(void) {
    scratch[0] = 9001;
    scratch[3] = 9002;
    for (int ay = 0; ay < 32; ++ay) {
        for (int ax = 0; ax < 32; ++ax) {
            unsigned a = 32 * ay + ax;
            for (int by = 0; by < 32; ++by) {
                for (int bx = 0; bx < 32; ++bx) {
                    unsigned b = 32 * by + bx;
                    int dx = bx - ax, dy = by - ay;
                    scratch[1] = -128;
                    scratch[2] = 128;
                    float r = distance_squared(a, b, &scratch[1]);
                    if (r != (float)(dx * dx + dy * dy)) return __LINE__;
                    if (scratch[1] != dx || scratch[2] != dy) return __LINE__;
                    if (scratch[0] != 9001 || scratch[3] != 9002) return __LINE__;
                }
            }
        }
    }

    const unsigned outside[] = {1024, 1025, 0x80000000u, 0xffffffffu};
    scratch[1] = 133;
    scratch[2] = -179;
    for (unsigned i = 0; i < 4; ++i) {
        unsigned n = outside[i];
        if (distance_squared(n, 1023, &scratch[1]) != -1) return __LINE__;
        if (distance_squared(0, n, &scratch[1]) != -1) return __LINE__;
        if (distance_squared(n, n, &scratch[1]) != -1) return __LINE__;
        if (scratch[0] != 9001 || scratch[1] != 133 || scratch[2] != -179 || scratch[3] != 9002)
            return __LINE__;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
