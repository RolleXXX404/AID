/* Independent scalar oracle for Linux, QEMU user mode and Wasm. */
#if defined(AID_GUARD_PAGES)
#define _GNU_SOURCE
#include <sys/mman.h>
#include <unistd.h>
#endif
#include <stdint.h>
#include <stddef.h>

#if defined(__wasm__)
extern uint32_t mix8(uint32_t *, const uint32_t *, const uint32_t *, uint32_t);
extern uint32_t bias7(uint64_t *, uint64_t);
extern uint32_t prefix16(uint32_t *);
extern uint32_t peak31(const uint32_t *);
extern uint64_t floor13(const uint64_t *);
extern uint32_t scaled24(const uint32_t *);
extern uint32_t priority16(const uint32_t *);
#if defined(AID_DISPATCH)
extern uint32_t aid_pick(const uint32_t *);
#endif
#else
#include "module.h"
#endif

#define CHECK(c) do { if (!(c)) return 1 + __LINE__ % 254; } while (0)
#define SEED64 UINT64_C(0xffffffffffffff37)

static uint32_t state = UINT32_C(0x605dea19);
static uint32_t word(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static uint32_t maximum(const uint32_t *p) {
    uint32_t result = 123;
    for (unsigned i = 0; i < 31; ++i) {
        uint32_t v = p[i] % 1024;
        if ((p[i] & 4096) || v < 2 || v >= 197) continue;
        uint32_t score = v * 2144 + i;
        if (score > result) result = score;
    }
    return result;
}

static uint32_t scaled(const uint32_t *p) {
    uint32_t top = 100;
    for (unsigned i = 1; i < 25; ++i) {
        uint32_t value = (p[i] % 65536) * ((p[i] / 65536) % 64) * 64;
        if (value > top) top = value;
    }
    return top;
}

static uint32_t priority(const uint32_t *p) {
    uint32_t top = 0;
    for (unsigned i = 1; i < 16; i += 2) {
        uint32_t value = (p[i] % 65536) * ((p[i] / 65536) % 64);
        if (value > top) top = value;
    }
    return top + UINT32_C(0x80000000);
}

static uint64_t minimum(const uint64_t *p) {
    uint64_t result = SEED64;
    for (unsigned i = 1; i < 13; ++i) {
        uint64_t v = (p[i] + i) ^ 53;
        if ((p[i] & 2) && v < result) result = v;
    }
    return result;
}

#if defined(AID_DISPATCH)
static uint32_t dispatch(const uint32_t *p) {
    uint32_t product = 0, choice = 0;
    for (unsigned i = 0; i < 16; ++i) {
        uint32_t units = p[i] % 65536;
        if ((p[i] >> 31) || !units || units > 64) continue;
        uint32_t score = units * (1 + (p[i] / 65536) % 256);
        if (score >= product) {
            choice = i;
            product = score;
        }
    }
    return product * 16 + choice;
}

#if !defined(__wasm__)
static int delivery(unsigned n, uint32_t id) {
    uint64_t expected = id;
    uint32_t code = n % 6;
    uint64_t choice = code == 1 ? 0 : (id | UINT64_C(1));
    uint64_t count = (n & 16) ? 65536 : 1;
    uint64_t first = UINT64_MAX - count;
    uint64_t in[4] = {expected, 0, first, count};
    uint64_t out[4] = {8, 9, 10, 11};
    uint32_t before = (n & 8) ? UINT32_MAX : id;
    _Atomic uint32_t head = before, tail = before;
    if (code == 2) in[0] ^= 1;
    if (code == 3) in[1] = 3;
    if (code == 4) in[3] = (n & 16) ? 65537 : 0;
    if (code == 5) ++in[2];
    CHECK(aid_deliver(in, &head, before+1, out, &tail, before+1, expected, choice) == code);
    CHECK(head == before + (code == 0) && tail == before + (code == 0));
    if (code) {
        for (unsigned i = 0; i < 4; ++i) CHECK(out[i] == 8+i);
    } else {
        CHECK(out[0] == expected && out[1] == choice && out[2] == first && out[3] == UINT64_MAX);
    }
    return 0;
}
#endif
#endif

static int sweep(void) {
    _Alignas(64) uint32_t a[33], b[33], d[18];
    _Alignas(64) uint64_t t[15], v[9];
    for (unsigned n = 0; n < 4096; ++n) {
        unsigned offset = n & 1;
        uint32_t key = word();
        uint64_t high = word();
        uint64_t bias = (high << 32) + word();
        for (unsigned i = 0; i < 33; ++i) {
            a[i] = n == 0 ? 0 : n == 1 ? UINT32_MAX : n == 2 ? 196 : word();
            b[i] = word();
        }
        for (unsigned i = 0; i < 15; ++i) {
            high = word();
            t[i] = n == 0 ? 0 : n == 1 ? UINT64_MAX : (high << 32) + word();
        }
        if (n >= 3 && n < 34) {
            for (unsigned i = 0; i < 31; ++i) a[offset+i] = i == n-3 ? 196 : 197;
        }
        CHECK(peak31(a + offset) == maximum(a + offset));
        CHECK(scaled24(a + offset) == scaled(a + offset));
        CHECK(priority16(a + offset) == priority(a + offset));
        CHECK(floor13(t + offset) == minimum(t + offset));
        const uint32_t *x = a + offset;
        /* Identical or partially overlapping read-only ranges are legal. */
        const uint32_t *y = n % 3 == 0 ? x : n % 3 == 1 ? x + 1 : b + offset;
        for (unsigned i = 0; i < 18; ++i) d[i] = 77;
        CHECK(mix8(d + offset, x, y, key) == 8);
        for (unsigned i = 0; i < 18; ++i) {
            unsigned k = i - offset;
            CHECK(d[i] == (k < 8 ? (x[k] + y[k]) ^ key : 77));
        }
        for (unsigned i = 0; i < 9; ++i) v[i] = t[i];
        CHECK(bias7(v + offset, bias) == 7);
        for (unsigned i = 0; i < 9; ++i)
            CHECK(v[i] == t[i] + (i - offset < 7 ? bias : 0));
        for (unsigned i = 0; i < 18; ++i) d[i] = a[i];
        uint32_t total = 0, result = prefix16(d + offset);
        for (unsigned i = 0; i < 16; ++i) {
            total += x[i];
            CHECK(d[i + offset] == total);
        }
        CHECK(total == result && d[16 + offset] == a[16 + offset]);
        CHECK(!offset || d[0] == a[0]);
#if defined(AID_DISPATCH)
        for (unsigned i = 0; i < 16; ++i) {
            uint32_t r = word();
            b[i+offset] = n == 0 ? 0 : n == 1 ? UINT32_MAX : n == 2 ? 64 :
                          n == 3 ? 0x00ff0040u : (r & 0xffff0000u) + (r & 127);
        }
        CHECK(aid_pick(b+offset) == dispatch(b+offset));
#if !defined(__wasm__)
        CHECK(delivery(n, key) == 0);
#endif
#endif
#if !defined(__wasm__)
        uint32_t payload = 91;
        _Atomic uint32_t tail = UINT32_MAX, ready = n & 1;
        CHECK(try_offer(&payload, &tail, 0, &ready, key) == !(n & 1));
        CHECK(tail == ((n & 1) ? 0 : UINT32_MAX));
        CHECK(payload == ((n & 1) ? key : 91));
#endif
    }
    return 0;
}

#if defined(AID_GUARD_PAGES)
/* Separate writable pages with inaccessible neighbors. Repeat at both ends.
   Byte ranges at the right edge need only their declared word alignment. */
static int guard(int right) {
    long page = sysconf(_SC_PAGESIZE);
    CHECK(page >= 4096);
    uint8_t *map = mmap(NULL, (size_t)page * 7, PROT_NONE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(map != MAP_FAILED);
    for (unsigned i = 1; i < 7; i += 2)
        CHECK(mprotect(map + page*i, (size_t)page, PROT_READ | PROT_WRITE) == 0);
#define EDGE(k, type, n) ((type *)(map + page*(k) + (right ? page - (n)*sizeof(type) : 0)))
    uint32_t *p = EDGE(1, uint32_t, 31);
    uint64_t *q = EDGE(3, uint64_t, 13);
    for (uint32_t i = 0; i < 31; ++i) p[i] = i+2;
    for (uint32_t i = 0; i < 13; ++i) q[i] = UINT64_MAX - i*8;
    CHECK(mprotect(map + page, (size_t)page, PROT_READ) == 0);
    CHECK(mprotect(map + page*3, (size_t)page, PROT_READ) == 0);
    CHECK(peak31(p) == maximum(p) && floor13(q) == minimum(q));
    const uint32_t *words = EDGE(1, uint32_t, 25);
    CHECK(scaled24(words) == scaled(words));
    const uint32_t *tags = EDGE(1, uint32_t, 16);
    CHECK(priority16(tags) == priority(tags));
    const uint32_t *a = EDGE(1, uint32_t, 8);
    uint32_t *d = EDGE(5, uint32_t, 8);
    for (unsigned i = 0; i < 8; ++i) d[i] = 0;
    CHECK(mix8(d, a, a, 17) == 8);
    for (unsigned i = 0; i < 8; ++i) CHECK(d[i] == ((2*a[i]) ^ 17));
#if defined(AID_DISPATCH)
    const uint32_t *lanes = EDGE(1, uint32_t, 16);
    CHECK(aid_pick(lanes) == dispatch(lanes));
#endif
    uint64_t *t = EDGE(5, uint64_t, 7);
    for (unsigned i = 0; i < 7; ++i) t[i] = UINT64_MAX - i;
    CHECK(bias7(t, 3) == 7);
    for (unsigned i = 0; i < 7; ++i) CHECK(t[i] == (uint64_t)2-i);
    CHECK(munmap(map, (size_t)page * 7) == 0);
    return 0;
}
#endif

#if defined(__wasm__)
int test_cases(void) { return sweep(); }
#else
int main(void) {
#if defined(AID_GUARD_PAGES)
    CHECK(guard(0) == 0 && guard(1) == 0);
#endif
    return sweep();
}
#endif
