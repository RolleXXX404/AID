/* A byte oracle checks the two sentinel rows, gaps and all unselected fields. */
#include "rows.h"

static Aid_Entry data[82];

static void reset(void) {
    unsigned char *p = (unsigned char *) data;
    for (unsigned i = 0; i < sizeof(data); ++i) p[i] = 0xa5;
    for (unsigned i = 0; i < 82; ++i) {
        data[i].tag = i + 100;
        data[i].value = UINT32_MAX - i;
    }
}

static int good(unsigned index, uint32_t value, int stamped) {
    const unsigned char *p = (const unsigned char *) data;
    for (unsigned k = 0; k < 82; ++k) {
        uint32_t expect = k == index ? value : UINT32_MAX - k;
        if (stamped && k > 0 && k <= 8) expect = k;
        if (data[k].tag != k + 100 || data[k].value != expect) return 0;
        for (unsigned j = 0; j < 16; ++j)
            if ((j % 8) >= 4 && p[k*16+j] != 0xa5) return 0;
    }
    return 1;
}

int test_abi(void) {
    for (unsigned n = 0; n < 85; ++n) {
        uint64_t i = n < 82 ? n : n == 82 ? UINT32_MAX : n == 83 ? UINT64_C(1)<<32 : UINT64_MAX;
        reset();
        uint32_t got = replace_at(data+1, i, 0, n+1);
        if (got != (n < 80 ? UINT32_MAX - n - 1 : 0)) return 1;
        if (!good(n < 80 ? n + 1 : 100, n+1, 0)) return 2;
    }
    for (unsigned n = 0; n < 10; ++n) {
        reset();
        uint32_t got = from_slice(data+1, n == 9 ? UINT32_MAX : n);
        if (got != (n < 8 ? n+101 : 0)) return 3;
        if (!good(n < 8 ? n+41 : 100, UINT32_MAX, 0)) return 4;
    }
    reset();
    if (stamp(data+1) || !good(100, 0, 1)) return 5;
    return 0;
}

int main(void) {return test_abi();}
