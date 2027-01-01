/* Pass stable C11 atomic objects through the generated AID interface. */
#include "choice.h"

int test_abi(void) {
    const uint32_t indices[] = {0, 1, 2, 3, 4, 5, 8, 0x7fffffffu, 0x80000000u, UINT32_MAX};
    const uint32_t flags[] = {0, 1, 2, 0x80000000u, UINT32_MAX};
    const uint32_t table[] = {0, 101, 202, UINT32_MAX};
    unsigned calls = 0;
    for (unsigned i = 0; i < sizeof indices / sizeof indices[0]; ++i) {
        _Atomic uint32_t index = indices[i];
        for (unsigned a = 0; a < sizeof flags / sizeof flags[0]; ++a) {
            _Atomic uint32_t primary = flags[a];
            for (unsigned b = 0; b < sizeof flags / sizeof flags[0]; ++b) {
                _Atomic uint32_t backup = flags[b];
                uint32_t want = indices[i] < 4 && (flags[a] || flags[b]) ? table[indices[i]] : 9;
                if (read_enabled(&index, &primary, &backup, table) != want) return __LINE__;
                ++calls;
            }
        }
    }
    return calls == 250 ? 0 : __LINE__;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
