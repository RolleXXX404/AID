/* Observes a candidate on every row boundary. The active bank is separate
   from the input pages, the candidate ledger and the proposed bank index. */
#include "prefix.h"

static uint32_t banks[2][26], page[8][8], active;
static uint32_t before[26], prior[26], expected[26];

#define CHECK(ok) do { if (!(ok)) return __LINE__; } while (0)

static uint32_t same(const uint32_t *a, const uint32_t *b) {
    for (unsigned j = 0; j < 26; ++j)
        if (a[j] != b[j]) return 0;
    return 1;
}

static uint32_t position(uint32_t n) {
    return (197 * n + 31) % 768;
}

static int load(uint32_t count, uint32_t wait, uint32_t duplicate, uint32_t outside) {
    const uint32_t live = active;
    uint32_t *candidate = banks[live ^ 1];
    uint32_t choice = live;
    for (unsigned j = 0; j < 26; ++j) {
        prior[j] = banks[live][j];
        expected[j] = 0;
    }
    CHECK(clear_set(candidate) == 0 && same(candidate, expected));
    for (uint32_t start = 0; start < count; start += 8) {
        uint32_t filled = count - start;
        if (filled > 8) filled = 8;
        for (uint32_t i = 0; i < filled; ++i) {
            uint32_t n = start + i;
            page[i][0] = n == outside ? 768 : position(n == duplicate ? n - 1 : n);
            page[i][5] = n < 69 ? n + 1 : 0;
        }
        for (uint32_t i = 0; i < filled; ++i) {
            uint32_t n = start + i, cell = page[i][0];
            for (unsigned j = 0; j < 26; ++j) before[j] = candidate[j];
            uint32_t status = append_row(candidate, page[i], n);
            CHECK(active == live && same(prior, banks[live]));
            if (n == outside || n == duplicate) {
                CHECK(status == (n == outside ? 2u : 3u));
                CHECK(same(before, candidate));
                return 0;
            }
            CHECK(status == 0);
            expected[cell / 32] |= UINT32_C(1) << (cell % 32);
            expected[24] += page[i][5] != 0;
            ++expected[25];
            CHECK(same(expected, candidate));
            if (n + 1 < count) {
                CHECK(seal_set(candidate, count, wait, live, &choice) == 1);
                CHECK(choice == live);
            }
        }
    }
    uint32_t status = seal_set(candidate, count, wait, live, &choice);
    CHECK(active == live && same(prior, banks[live]));
    if (count == 0 || count > 384 || wait != expected[24]) {
        CHECK(status == 1 && choice == live);
        return 0;
    }
    CHECK(status == 0 && choice == (live ^ 1));
    active = choice;
    CHECK(same(expected, banks[active]));
    return 0;
}

int test_abi(void) {
    uint32_t none = UINT32_MAX;
    CHECK(!load(0, 0, none, none));
    for (uint32_t n = 1; n <= 384; ++n) {
        uint32_t old = active;
        int code = load(n, n < 69 ? n : 69, none, none);
        if (code) return code;
        CHECK(active != old);
    }
    uint32_t live = active;
    for (uint32_t i = 8; i < 384; i += 8) {
        CHECK(!load(384, 69, i, none));
        CHECK(active == live);
    }
    CHECK(!load(384, 68, none, none));
    CHECK(!load(384, 69, none, 383));
    CHECK(active == live);
    CHECK(!load(384, 69, none, none));
    CHECK(active == (live ^ 1));
    return 0;
}

#ifndef __wasm32__
int main(void) {
    return test_abi();
}
#endif
