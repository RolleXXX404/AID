/* Independent relational oracle. No signed overflow or implementation-defined
 * casts for the words next to the extrema. */
#include "ranges.h"

#define CHECK(name, word) \
    static int test_##name(word x, word low, word high, uint32_t inside, uint32_t outside) { \
        int b = low <= x && x <= high; \
        return inside == (uint32_t)b && outside == (uint32_t)!b; \
    }
CHECK(i32, int32_t)
CHECK(i64, int64_t)
CHECK(u32, uint32_t)
CHECK(u64, uint64_t)

static int one(uint32_t u32, uint64_t u64, int32_t i32, int64_t i64) {
    #include "calls.h"
    const uint32_t values[] = {71, 72, 73, 74};
    const Aid_Cursor cursor = {u32, 99};
    if (lookup(&cursor, values) != (u32 >= 1 && u32 <= 4 ? values[u32 - 1] : 0)) return __LINE__;
    if (translate(i32) != (i32 >= -4 && i32 < 4 ? i32 + 4 : -1)) return __LINE__;
    return 0;
}

int test_abi(void) {
    for (int32_t k = 0; k < 65536; k++) {
        if (one(k, k, k, k)) return __LINE__;
        if (one(UINT32_MAX-k, UINT64_MAX-k, INT32_MAX-k, INT64_MAX-k)) return __LINE__;
        if (one(0x80000000u+k, UINT64_C(0x8000000000000000)+k, INT32_MIN+k, INT64_MIN+k)) return __LINE__;
        if (one(0x7fffffffu-k, UINT64_C(0x7fffffffffffffff)-k, -1-k, -1-k)) return __LINE__;
    }
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
