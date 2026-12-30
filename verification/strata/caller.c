/* Same freestanding client for all pointer widths. All AID declarations
   and the layout of Aid_Robot come from the target-specific headers. */
#include "archive.h"
#include "dispatch.h"
#include "fleet.h"
#include "floor.h"
#include "routing.h"
#include "telemetry.h"

static uint32_t frontier[24], walls[24], wave[24];
static uint32_t request[16], award[2], event[8], traffic[2];
static Aid_Robot robot;

#define EXPECT(p) do { if (!(p)) return __LINE__; } while (0)

static uint32_t delta(uint32_t x, uint32_t y) {
    return x < y ? y - x : x - y;
}

int test_abi(void) {
    request[0] = 0x31525453;
    request[1] = 1;
    request[4] = 1000000;
    for (uint32_t count = 1; count <= 384; ++count) {
        uint32_t words = str_size(count);
        EXPECT(words == 808 + 8 * count);
        request[2] = words;
        request[5] = count;
        request[10] = count * request[4];
        EXPECT(str_header(request, words) == count);
        ++request[10];
        EXPECT(str_header(request, words) == 0);
    }
    EXPECT(str_size(385) == 0);
    EXPECT(str_visit(UINT32_MAX) == UINT32_MAX);
    EXPECT(str_dock(8) == 768);
    for (uint32_t k = 0; k < 384; ++k) {
        uint32_t cell = k + 32;
        EXPECT(str_spawn(&robot, k, 37, cell) == 1);
        EXPECT(robot.cell == cell && robot.prev == cell && robot.wait == 0);
        EXPECT(str_valid(&robot, str_dock(robot.goal), 0) == 1);
        uint32_t words[8] = {robot.cell, robot.phase, robot.goal, robot.energy,
                             robot.delivered, robot.wait, robot.prev, robot.moves};
        EXPECT(str_event(words, 123, k, event) == 8);
        EXPECT(event[0] == 123 && event[1] == k && event[2] == cell && event[3] == cell);
        EXPECT(str_observe(event, traffic) == 1);
        EXPECT(traffic[1] == cell + 1024 * cell);
        award[0] = 0;
        uint32_t bid = str_bid(k, k, 1);
        EXPECT(str_claim(award, k, bid, 0) == 1);
        EXPECT(str_claim(award, k, bid, 0) == 0);
        EXPECT(str_accept(award, k, cell, cell - 32, 0) == cell - 32);
        EXPECT(str_accept(award, k, cell, cell - 32, 1) == cell);
    }
    /* Reference via Manhattan distance, independent of the bitset shifts. */
    for (uint32_t seed = 0; seed < 768; ++seed) {
        uint32_t y = seed / 32, x = seed % 32;
        frontier[y] = UINT32_C(1) << x;
        for (uint32_t r = 0; r < 24; ++r)
            walls[r] = UINT32_C(1) << ((seed + r + 1) % 32);
        uint32_t changed = str_expand(frontier, walls, wave);
        uint32_t expected = 0;
        for (uint32_t r = 0; r < 24; ++r) {
            uint32_t row = 0;
            for (uint32_t c = 0; c < 32; ++c)
                if (delta(x, c) + delta(y, r) <= 1)
                    row |= UINT32_C(1) << c;
            EXPECT(wave[r] == (row & ~walls[r]));
            expected |= wave[r] ^ frontier[r];
        }
        EXPECT(changed == expected);
        frontier[y] = 0;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) {
    return test_abi();
}
#endif
