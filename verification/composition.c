/* Exercise both nested update calls and a loop in a private FP procedure. */
#include "numbers.h"

int test_abi(void) {
    for (uint32_t j=0; j<1026; ++j) {
        uint32_t i = j == 1025 ? UINT32_MAX : j;
        Aid_State state = {i, j+11};
        if (step_pair(&state) != (i >= 999)) return 1;
        if (state.iteration != (i < 999 ? i+2 : i)) return 2;
        if (state.tag != (i < 999 ? 4 : j+11)) return 3;
    }
    Real data[66];
    for (unsigned j=0; j<512; ++j) {
        for (int i=0; i<66; ++i) data[i] = (Real)(i*(int)j-1305);
        if (process(data+1)) return 4;
        for (int i=0; i<66; ++i) {
            Real value = (Real)(i*(int)j-1305);
            if (i && i != 65) value *= (Real)0.5;
            if (data[i] != value) return 5;
        }
    }
    return 0;
}

int main(void) {return test_abi();}
