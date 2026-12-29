/* Independent two-pixel oracle. Feed both inputs of the actual solver model first. */
#include <stdint.h>
#ifdef __wasm32__
typedef struct { uint32_t x, color; } Aid_Command;
#define DECLARE(fn) extern uint32_t fn(const uint32_t *, const uint32_t *, uint32_t, uint32_t *, uint32_t *, Aid_Command *)
DECLARE(compose);
DECLARE(route);
#else
#include "module.h"
#endif
#include "witness.h"

static uint32_t next_word(uint32_t *s) {
    *s = *s * 1664525u + 1013904223u;
    return *s;
}

int test_cases(void) {
    uint32_t seed = 77551u, leaked[2] = {0, 0};
    for (unsigned i = 0; i < 4098; ++i) {
        uint32_t row[11];
        for (unsigned k = 0; k < 11; ++k)
            row[k] = i < 2 ? examples[i][k] : next_word(&seed);
        const uint32_t *base = row, *priv = row + 2;
        for (unsigned bad = 0; bad < 2; ++bad) {
            uint32_t local[2] = {row[5], row[6]}, cast[2] = {row[7], row[8]};
            Aid_Command cmd = {row[9], row[10]};
            uint32_t status = bad ? route(base, priv, row[4], local, cast, &cmd)
                                  : compose(base, priv, row[4], local, cast, &cmd);
            if (status != 1) return 1;
            for (unsigned j = 0; j < 2; ++j) {
                if (cast[j] != (base[j] & row[4])) return 2;
                if (local[j] != (base[j] ^ priv[j])) return 3;
            }
            if (cmd.color != cast[0] || cmd.x != ((bad ? priv[1] : cast[1]) & 1u)) return 4;
            if (i < 2 && bad) leaked[i] = cmd.x;
        }
    }
    return leaked[0] == leaked[1] ? 5 : 0;
}

#ifndef __wasm32__
int main(void) {
    return test_cases();
}
#endif
