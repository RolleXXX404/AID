/* Same C11 cases for native Linux and freestanding QEMU userspace. */
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>

#ifdef AID_FREESTANDING
extern _Noreturn void finish(int);
extern void *memset(void *, int, size_t);
extern void *memcpy(void *, const void *, size_t);
extern int memcmp(const void *, const void *, size_t);
#define CHECK(x) do { if (!(x)) finish(1 + __LINE__ % 254); } while (0)
#define REPORT(...) ((void)0)
#else
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define REPORT printf
#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #x); \
    abort(); \
} } while (0)
#endif

typedef _Atomic uint32_t signal32;
_Static_assert(sizeof(signal32) == 4 && _Alignof(signal32) >= 4, "signal ABI");

extern uint64_t ipc_extra(uint64_t);
extern uint64_t peek(const uint64_t *, uint64_t);
extern uint32_t distance(const signal32 *, uint32_t);
extern uint64_t byte_count(uint64_t, uint64_t);
extern uint32_t post_signal(uint64_t *, signal32 *, uint32_t, uint64_t, uint64_t, uint64_t);
extern uint64_t ring_bytes(uint64_t);

#define LEN(a) (sizeof(a) / sizeof((a)[0]))

static void test_ipc(void) {
    /* Encode legal packages by total occupied registers and cap count.
       Everything not generated in the table has the all-ones error result. */
    static uint64_t table[65536];
    memset(table, 0xff, sizeof table);
    for (unsigned used = 0; used <= 7; used++)
        for (unsigned caps = 0; caps <= used && caps <= 4; caps++) {
            unsigned base = (used - caps) + 16 * caps;
            table[base] = 0;
            for (unsigned n = 1; n <= 256; n++)
                table[base + 32768 + 128 * (n - 1)] = n;
        }
    unsigned plain = 0, extended = 0, invalid = 0;
    for (uint64_t c = 0; c < LEN(table); c++) {
        uint64_t outside[] = {
            0, UINT64_C(0xffffffff0000ffff), UINT64_C(0xfe12ab3200000015),
            ((c * 2654435761u) << 32) | (65535 - c)
        };
        for (size_t j = 0; j < LEN(outside); j++) {
            uint64_t x8 = (c << 16) | outside[j];
            uint64_t got = ipc_extra(x8);
#ifdef AID_FREESTANDING
            if (got != table[c]) finish(42);
#else
            if (got != table[c]) {
                fprintf(stderr, "x8=%016" PRIx64 " expected=%" PRIu64 " got=%" PRIu64 "\n",
                        x8, table[c], got);
                abort();
            }
#endif
        }
        if (table[c] == UINT64_MAX) invalid++;
        else if (table[c]) extended++;
        else plain++;
    }
    CHECK(plain == 30 && extended == 7680 && invalid == 57826);
    REPORT("  PASS ipc_extra: 65536 x 4 = 262144 calls (per set %u short, %u extended, %u invalid)\n",
           plain, extended, invalid);
}

static const uint64_t edges[] = {
    0, 1, 2, 3, 7, 8, 9, 255, 256, 257, UINT32_MAX - 1, UINT32_MAX,
    UINT64_C(1) << 32, (UINT64_C(1) << 32) + 1, UINT64_MAX / 2,
    UINT64_C(1) << 63, UINT64_MAX - 1, UINT64_MAX
};

static void test_scalars(void) {
    /* Logical bytes from one header, n submission rows and 2*n completion rows. */
    uint64_t sizes[513] = {0};
    for (unsigned n = 1; n <= 256; n *= 2)
        sizes[n] = 64 + n * 64 + (2 * n) * 32;
    for (size_t n = 0; n < LEN(sizes); n++) CHECK(ring_bytes(n) == sizes[n]);
    const uint64_t words[] = {99, UINT64_MAX, 0, 42, 17, 16, 5, UINT64_C(1) << 63};
    for (size_t i = 0; i < LEN(words); i++) CHECK(peek(words, i) == words[i]);
    for (size_t i = 0; i < LEN(edges); i++) {
        uint64_t a = edges[i];
        CHECK(ring_bytes(a) == (a < LEN(sizes) ? sizes[a] : 0));
        CHECK(peek(words, a) == (a < LEN(words) ? words[a] : 0));
        signal32 tail = (uint32_t)a;
        for (size_t j = 0; j < LEN(edges); j++) {
            uint64_t b = edges[j];
            uint64_t diff = (UINT64_C(1) << 32) + (uint32_t)a - (uint32_t)b;
            CHECK(distance(&tail, (uint32_t)b) == (uint32_t)diff);
            CHECK(byte_count(a, b) == (a && b > UINT64_MAX / a ? 0 : a * b));
        }
    }
    REPORT("  PASS ring_bytes=%zu peek=%zu distance=%zu byte_count=%zu\n",
           LEN(sizes) + LEN(edges), LEN(words) + LEN(edges),
           LEN(edges) * LEN(edges), LEN(edges) * LEN(edges));
}

static void test_row(void) {
    unsigned published = 0, cancelled = 0;
    for (size_t i = 0; i < LEN(edges); i++)
        for (size_t j = 0; j < LEN(edges); j++) {
            uint64_t handle = edges[i], mask = edges[j], tag = ~(handle ^ mask);
            uint32_t before = (uint32_t)mask, next = before + 1u;
            signal32 tail = before;
            _Alignas(64) uint64_t lanes[24];
            uint64_t expected[24];
            for (size_t k = 0; k < LEN(lanes); k++)
                lanes[k] = expected[k] = UINT64_C(0xabababab00000000) + k;
            uint32_t result = post_signal(lanes + 8, &tail, next, tag, handle, mask);
            if (handle <= UINT32_MAX) {
                uint64_t row[8] = {28, tag, handle, mask, 0, 0, 0, 0};
                memcpy(expected + 8, row, sizeof row);
                CHECK(result == 0 && atomic_load(&tail) == next);
                published++;
            } else {
                CHECK(result == 1 && atomic_load(&tail) == before);
                cancelled++;
            }
            CHECK(memcmp(lanes, expected, sizeof lanes) == 0);
        }
    CHECK(published == 216 && cancelled == 108);
    REPORT("  PASS post_signal: published=%u cancelled=%u, neighboring rows unchanged\n",
           published, cancelled);
}

#ifndef AID_FREESTANDING
/* The reader acknowledges each observed message before the producer reuses the row.
   The counter wraps once. A process timeout is enforced by native.py. */
enum { N = 50000 };
static const uint32_t start = UINT32_MAX - N / 2;
static _Alignas(64) uint64_t row[8];
static _Alignas(64) signal32 tail;
static _Alignas(64) signal32 ack;

static void *producer(void *unused) {
    (void)unused;
    for (uint32_t i = 1; i <= N; i++) {
        while (atomic_load_explicit(&ack, memory_order_acquire) != start + i - 1u)
            sched_yield();
        CHECK(post_signal(row, &tail, start + i, i, i + 1u, ~(uint64_t)i) == 0);
    }
    return NULL;
}

static void test_handoff(void) {
    pthread_t writer;
    atomic_init(&tail, start);
    atomic_init(&ack, start);
    CHECK(atomic_is_lock_free(&tail));
    CHECK(pthread_create(&writer, NULL, producer, NULL) == 0);
    for (uint32_t i = 1; i <= N; i++) {
        uint32_t occupied;
        while ((occupied = distance(&tail, start + i - 1u)) == 0)
            sched_yield();
        CHECK(occupied == 1);
        uint64_t expected[8] = {28, i, i + 1u, ~(uint64_t)i, 0, 0, 0, 0};
        CHECK(memcmp(row, expected, sizeof row) == 0);
        atomic_store_explicit(&ack, start + i, memory_order_release);
    }
    CHECK(pthread_join(writer, NULL) == 0);
    REPORT("  PASS two threads: %d handoffs, one u32 wrap\n", N);
}
#endif

int main(void) {
    test_ipc();
    test_scalars();
    test_row();
#ifndef AID_FREESTANDING
    test_handoff();
#endif
    return 0;
}
