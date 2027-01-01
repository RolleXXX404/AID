/* Independent AID relay caller. An unchanged signal here has the same value
 * at every acquire. Varying observations are tested in the source model. */
#include "module.h"

int test_abi(void) {
    const uint32_t cursors[] = {0, 7, UINT32_MAX-1, UINT32_MAX};
    const uint32_t words[] = {0, 1, 0x80000000u, UINT32_MAX};
    for (unsigned a = 0; a < 4; ++a)
    for (unsigned b = 0; b < 4; ++b)
    for (unsigned t = 0; t < 2; ++t)
    for (unsigned c = 0; c < 16; ++c)
    for (unsigned r = 0; r < 4; ++r)
    for (unsigned e = 0; e < 4; ++e) {
        uint32_t h = cursors[a], k = cursors[b], shift = words[b];
        uint32_t cmd = c == 15 ? UINT32_MAX : c;
        Aid_Request in = {h ^ t, cmd}, out = {0xfeed, 0xabcd};
        _Atomic uint32_t head = h, tail = k, ready = words[r], epoch = words[e];
        Aid_Pass want = t ? Aid_Pass_Stale :
            (cmd < 1 || cmd > 12) ? Aid_Pass_Invalid :
            words[r] == 0 ? Aid_Pass_Busy :
            words[e] != shift ? Aid_Pass_Switched : Aid_Pass_Ok;
        Aid_Pass result = forward(&in, &head, h+1, &out, &tail, k+1, &ready, &epoch, h, shift);
        if (result != want || !Aid_valid_Pass(result)) return __LINE__;
        if (in.serial != (h ^ t) || in.command != cmd) return __LINE__;
        if (ready != words[r] || epoch != words[e]) return __LINE__;
        if (want == Aid_Pass_Ok) {
            if (out.serial != h || out.command != cmd) return __LINE__;
            if (head != h+1 || tail != k+1) return __LINE__;
        } else {
            if (out.serial != 0xfeed || out.command != 0xabcd) return __LINE__;
            if (head != h || tail != k) return __LINE__;
        }
    }
    return 0;
}

int main(void) { return test_abi(); }
