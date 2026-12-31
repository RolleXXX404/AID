/* Independent single-vacancy tests. A small cycle visits one residue class. */
#include "board.h"

enum { Cells = 384 };
static Aid_Garden room;

int test_abi(void) {
    for (unsigned j = 0; j < Cells; j++) {
        room.rock[j] = 1;
        room.body[j] = Cells;
        if (next_cell(j) != (j + Step) % Cells) return __LINE__;
    }
    if (next_cell(Cells) != Cells || next_cell(UINT32_MAX) != Cells) return __LINE__;
    uint32_t hits = 0, misses = 0;
    for (unsigned initial = 0; initial < Cells; ++initial) {
        if (probe(&room, 0, initial, Cells, Cells, Cells, Cells) != Cells)
            return __LINE__;
        for (unsigned free_cell = 0; free_cell < Cells; ++free_cell) {
            room.rock[free_cell] = 0;
            uint32_t result = probe(&room, 0, initial, Cells, Cells, Cells, Cells);
            room.rock[free_cell] = 1;
            if (initial % Divisor == free_cell % Divisor) {
                if (result != free_cell) return __LINE__;
                ++hits;
            } else {
                if (result != Cells) return __LINE__;
                ++misses;
            }
        }
        /* The only open cell can still be excluded by each actor. */
        room.rock[initial] = 0;
        room.body[0] = initial;
        if (probe(&room, 1, initial, Cells, Cells, Cells, Cells) != Cells) return __LINE__;
        if (probe(&room, 0, initial, initial, Cells, Cells, Cells) != Cells) return __LINE__;
        if (probe(&room, 0, initial, Cells, initial, Cells, Cells) != Cells) return __LINE__;
        if (probe(&room, 0, initial, Cells, Cells, initial, Cells) != Cells) return __LINE__;
        if (probe(&room, 0, initial, Cells, Cells, Cells, initial) != Cells) return __LINE__;
        room.rock[initial] = 1;
    }
    if (hits != Cells * Cells / Divisor || hits + misses != Cells * Cells) return __LINE__;
    return 0;
}
#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
