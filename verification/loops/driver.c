/* Independent scalar checks of the public, uninstrumented functions. */
#include <stdint.h>
#if defined(__wasm__)
extern uint32_t update31(uint32_t *, const uint32_t *, uint32_t);
extern uint32_t prefix64(const uint32_t *, uint64_t);
extern uint32_t scan64(const uint32_t *, uint32_t);
extern uint32_t sum64(const uint32_t *, uint32_t);
extern uint32_t nested(uint32_t *, uint32_t);
extern uint64_t high_indices(uint64_t);
extern uint32_t triangle(uint32_t);
extern uint32_t stop_early(const uint32_t *, uint32_t);
extern uint32_t shifted(uint32_t *, const uint32_t *, uint64_t);
extern uint64_t rebased(uint64_t *, uint64_t);
#else
#include "module.h"
#endif

#define VERIFY(e)                                                                                            \
    do {                                                                                                     \
        if (!(e))                                                                                            \
            return 1 + (__LINE__ % 254);                                                                     \
    } while (0)

static uint32_t state = UINT32_C(0x86593c1f);
static uint32_t next_word(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static uint32_t reference(uint32_t *v, uint32_t stop) {
    uint32_t x = 0, y = 7;
    for (unsigned i = 0; i < 17; ++i) {
        for (unsigned j = 1; j <= 5; ++j) {
            uint32_t previous = x;
            x = (v[i] & j) ? x + j : y + i;
            y = previous ^ (i + j);
        }
        v[i] += x;
        if (i == stop)
            return y;
    }
    return x ^ y;
}

static uint32_t guarded(const uint32_t *data, uint32_t n) {
    uint64_t total = n;
    for (unsigned i = 0; i < 19; ++i) {
        total += data[i];
        if (total > UINT32_MAX)
            return i;
        if (!(total & 3))
            total /= 2;
    }
    return (uint32_t)total;
}

int test_cases(void) {
    static const uint64_t bounds[] = {
        0, 1, 2, 3, 4, 15, 16, 17, 30, 31, 32, 33, 63, 64, 65, UINT32_MAX, UINT64_C(0x100000004), UINT64_MAX};
    for (unsigned test = 0; test < 2048; ++test) {
        uint32_t source[64], dst[34], live[19], wanted[19];
        uint32_t key = next_word();
        uint64_t count = test < 66 ? test : bounds[test % (sizeof(bounds) / sizeof(bounds[0]))];
        for (unsigned i = 0; i < 64; ++i) {
            uint32_t w = next_word();
            source[i] = test == 0 ? 0 : test == 1 ? UINT32_MAX : test % 4 ? w : w & 31;
        }
        for (unsigned i = 0; i < 34; ++i)
            dst[i] = 123;
        VERIFY(update31(dst + 1, source, key) == 31);
        VERIFY(dst[0] == 123 && dst[1] == 123 && dst[33] == 123);
        for (unsigned i = 1; i < 32; ++i)
            VERIFY(dst[i + 1] == ((source[i] + i) ^ key));
        uint32_t sum = 0, scan = key, prefix = count > 64 ? 99 : 0;
        for (unsigned i = 0; i < 64; ++i) {
            if (i)
                scan = (scan * 5) ^ source[i];
            if (i >= 3 && i < count && count <= 64)
                prefix += source[i];
            sum += source[i] ^ key;
        }
        VERIFY(scan64(source, key) == scan);
        VERIFY(sum64(source, key) == sum);
        VERIFY(prefix64(source, count) == prefix);
        VERIFY(stop_early(source, key) == guarded(source, key));
        for (unsigned i = 0; i < 19; ++i)
            live[i] = wanted[i] = source[i];
        uint32_t cut = test % 19;
        VERIFY(nested(live + 1, cut) == reference(wanted + 1, cut));
        for (unsigned i = 0; i < 19; ++i)
            VERIFY(live[i] == wanted[i]);
        uint32_t expected = key;
        for (unsigned i = 1; i <= 9; ++i)
            for (unsigned j = 0; j < i; ++j)
                expected = (expected + j) ^ i;
        VERIFY(triangle(key) == expected);
        uint64_t high = ~((uint64_t)key << 25);
        uint64_t seed = high;
        for (unsigned i = 17; i; --i)
            high = (high << 1) ^ (UINT64_MAX - i);
        VERIFY(high_indices(seed) == high);
        uint32_t row[66];
        uint64_t part[19];
        for (unsigned i = 0; i < 66; ++i)
            row[i] = key + i;
        VERIFY(shifted(row + 1, source, count) == (count > 60));
        for (unsigned i = 0; i < 66; ++i) {
            uint32_t expected_word = key + i;
            if (i >= 5 && count <= 60 && i - 5 < count)
                expected_word ^= source[i - 5];
            VERIFY(row[i] == expected_word);
        }
        for (unsigned i = 0; i < 19; ++i)
            part[i] = seed + i;
        VERIFY(rebased(part + 1, seed) == seed + 17 + (seed ^ (UINT64_MAX - 1)));
        VERIFY(part[0] == seed && part[18] == seed + 18);
        for (unsigned i = 1; i <= 17; ++i)
            VERIFY(part[i] == seed + i + (seed ^ (UINT64_MAX - 18 + i)));

#if !defined(__wasm__)
        uint32_t entry = 0;
        _Atomic uint32_t tail = UINT32_MAX;
        uint32_t stop = test % 24;
        VERIFY(snapshot(&entry, &tail, 0, key, key + stop * (stop + 1) / 2) == 0);
        VERIFY(entry == key && tail == 0);
        _Atomic uint32_t head = UINT32_MAX;
        uint32_t checksum = 0;
        for (unsigned i = 0; i < 16; ++i)
            checksum ^= source[i];
        VERIFY(inspect(source, &head, 0, checksum ^ (test & 1)) == (test & 1));
        VERIFY(head == ((test & 1) ? UINT32_MAX : 0));
        _Atomic uint32_t signal = test % 11;
        VERIFY(sample256(&signal) == (test % 11 <= 6 ? test % 11 + 1 : 7));
        _Atomic uint64_t n = count;
        uint32_t reduced = count > 32 ? 99 : 0;
        if (count <= 32)
            for (unsigned i = 0; i < count; ++i)
                reduced += source[i];
        VERIFY(poll_count(&n, source) == reduced);
        _Atomic uint32_t other = test % 3;
        VERIFY(route(&signal, &other) == (test % 11 ? test % 3 : 17));
        VERIFY(nested_poll(&signal, &other) == (test % 11 ? (test % 3 ? 129 : 67) : 19));
        uint64_t from[4] = {UINT64_MAX, 1, key, count}, to[4] = {0, 0, 0, 0};
        head = 9;
        tail = 19;
        VERIFY(copy_words(from, &head, 10, to, &tail, 20) == 0);
        for (unsigned i = 0; i < 4; ++i)
            VERIFY(to[i] == from[i]);
        VERIFY(head == 10 && tail == 20);
        uint64_t short_sum = 0;
        if (test % 6 <= 4)
            for (unsigned i = 0; i < test % 6; ++i)
                short_sum += from[i];
        VERIFY(sum_prefix(from, test % 6) == short_sum);
#endif
    }
    return 0;
}
#if !defined(__wasm__)
int main(void) { return test_cases(); }
#endif
