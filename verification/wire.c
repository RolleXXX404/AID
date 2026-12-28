/* Freestanding wire round trips on each native target under QEMU user-mode. */
#include <stdint.h>

extern uint64_t ipc_extra(uint64_t);
extern uint64_t ipc_encode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

int main(void) {
    unsigned accepted = 0, rejected = 0;
    for (uint64_t tag = 0; tag < 2; tag++) {
        uint64_t nr = tag * UINT16_MAX;
        uint64_t label = tag * UINT32_MAX;
        for (uint64_t words = 0; words < 16; ++words)
            for (uint64_t caps = 0; caps < 8; ++caps)
                for (uint64_t extra = 0; extra <= 257; ++extra) {
                    uint64_t got = ipc_encode(nr, label, words, caps, extra);
                    if (words + caps > 7 || caps > 4 || extra > 256) {
                        if (got != UINT64_MAX) return 11;
                        ++rejected;
                        continue;
                    }
                    uint64_t control = words + caps * 16;
                    if (extra) control += 32768 + (extra - 1) * 128;
                    if (got != (label << 32 | control << 16 | nr)) return 12;
                    if (ipc_extra(got) != extra) return 13;
                    ++accepted;
                }
    }
    return accepted == 15420 && rejected == 50628 ? 0 : 14;
}
