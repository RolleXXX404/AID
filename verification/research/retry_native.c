/* Timed leaves only. The arrays contain static snapshots and have no producer.
   Each implementation is a separately linked AArch64 object without LTO. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef _Atomic uint32_t cursor;
typedef uint32_t observer(const cursor *, uint32_t);
typedef uint32_t attempt(uint32_t);
typedef uint32_t offer(uint32_t *, cursor *, uint32_t, const cursor *, uint32_t);
extern observer first_observe_cq, second_observe_cq;
extern attempt first_attempts, second_attempts;
extern offer first_try_offer, second_try_offer;

enum { SAMPLES = 2048, WARMUP = 8, TASKS = 6 };
typedef struct { uint32_t head; cursor tail; } Sample;
static Sample rings[3][SAMPLES];
static uint32_t needs[2][SAMPLES];

static uint64_t nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

static void prepare(void) {
    static const uint32_t edges[] = {0, 0, 0, 1, 2, 8, 15, 16, 17, UINT32_MAX};
    uint32_t random = 27;
    for (uint32_t i = 0; i < SAMPLES; ++i) {
        random = random * 1664525u + 1013904223u;
        uint32_t head = i - SAMPLES / 2u;
        uint32_t delta[3] = {0, 1 + ((random >> 8) % 16), edges[(random >> 16) % 10]};
        for (unsigned k = 0; k < 3; ++k) {
            Sample *x = &rings[k][i];
            x->head = head;
            atomic_init(&x->tail, head + delta[k]);
            uint32_t want = delta[k] <= 16 ? delta[k] : 17;
            if (first_observe_cq(&x->tail, head) != want || second_observe_cq(&x->tail, head) != want ||
                atomic_load(&x->tail) != head + delta[k]) abort();
        }
        needs[0][i] = 1;
        needs[1][i] = i == 0 ? UINT32_MAX : (random >> 8) % 9;
        for (unsigned k = 0; k < 2; ++k) {
            uint32_t n = needs[k][i];
            uint32_t want = n == 0 ? 1 : n > 4 ? 5 : n;
            if (first_attempts(n) != want || second_attempts(n) != want) abort();
        }
        for (unsigned k = 0; k < 2; ++k) {
            cursor tail = UINT32_MAX, ready = k;
            uint32_t word = 11;
            if (first_try_offer(&word, &tail, 0, &ready, random) != 1-k ||
                word != (k ? random : 11) || atomic_load(&tail) != (k ? 0u : UINT32_MAX)) abort();
            word = 11;
            atomic_store(&tail, UINT32_MAX);
            if (second_try_offer(&word, &tail, 0, &ready, random) != 1-k ||
                word != (k ? random : 11) || atomic_load(&tail) != (k ? 0u : UINT32_MAX)) abort();
        }
    }
}

/* Only the outer, once-per-block dispatch is indirect. The call inside each
   timed loop goes straight to the corresponding first or second symbol. */
#define BENCH(label, p) \
static __attribute__((noinline,aligned(64))) uint64_t label(unsigned task, uint32_t count) { \
    uint64_t sum = 0; \
    if (task < 3) { \
        for (uint32_t i = 0; i < count; ++i) { \
            Sample *x = &rings[task][i % SAMPLES]; \
            sum += p##observe_cq(&x->tail, x->head); \
        } \
    } else if (task < 5) { \
        for (uint32_t i = 0; i < count; ++i) \
            sum += p##attempts(needs[task-3][i % SAMPLES]); \
    } else { \
        cursor tail = 0, ready = 1; \
        uint32_t word = 0; \
        for (uint32_t i = 0; i < count; ++i) \
            sum += p##try_offer(&word, &tail, i+1, &ready, i); \
        if (word != count - 1 || atomic_load(&tail) != count || sum != 0) abort(); \
    } \
    return sum; \
}

BENCH(first, first_)
BENCH(second, second_)

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    unsigned rounds = (unsigned)strtoul(argv[1], NULL, 10);
    uint32_t count = (uint32_t)strtoul(argv[2], NULL, 10);
    if (!count || count > (1u<<28) || count % SAMPLES || rounds < 4 || rounds > 512 || rounds % 2)
        return 1;
    prepare();
    uint64_t (*const run[])(unsigned, uint32_t) = {first,second};
    for (unsigned task = 0; task < TASKS; ++task) {
        uint64_t expected = 0;
        for (unsigned block = 0; block < rounds + WARMUP; ++block) {
            uint64_t duration[2];
            for (unsigned j = 0; j < 2; ++j) {
                unsigned i = (j + block) & 1u;
                uint64_t start = nanos();
                uint64_t checksum = run[i](task, count);
                duration[i] = nanos() - start;
                if (!block && !j) expected = checksum;
                if (checksum != expected || duration[i] == 0) abort();
            }
            if (block >= WARMUP)
                printf("%u %u %"PRIu64" %"PRIu64" %"PRIu64"\n",
                       task, block-WARMUP, expected, duration[0], duration[1]);
        }
    }
    return 0;
}
