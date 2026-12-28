/* Native AArch64: three implementations of identical N=8 access decisions
   per language. The AID and Rust objects are separate and linked without LTO. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef _Atomic uint32_t cursor;
typedef uint32_t index_fn(const cursor *, uint32_t);
typedef uint32_t access_fn(const cursor *, uint32_t, uint32_t);
typedef uint32_t offset_fn(uint32_t, uint32_t);
typedef uint32_t post_fn(uint64_t *, cursor *, uint32_t, uint64_t, uint64_t, uint64_t, uint32_t);
typedef uint32_t take_fn(const uint64_t *, cursor *, uint32_t, uint64_t, uint64_t, uint64_t, uint64_t);
typedef uint32_t wake_fn(const cursor *);

#define DECLARE(p) \
    extern access_fn p##sq_space, p##sq_write_offset, p##cq_read_offset; \
    extern offset_fn p##sq_offset, p##cq_offset; \
    extern index_fn p##distance, p##sq_write_offset__n_8, p##cq_read_offset__n_8; \
    extern post_fn p##post_notify; \
    extern take_fn p##accept_cqe; \
    extern wake_fn p##need_wakeup; \
    static inline uint32_t p##split_write(const cursor *h, uint32_t i) { \
        return p##sq_space(h,i,8) ? p##sq_offset(i,8) : 0; \
    } \
    static inline uint32_t p##split_read(const cursor *t, uint32_t i) { \
        uint32_t ready = p##distance(t,i); \
        return ready == 0 ? 0 : ready > 16 ? 1 : p##cq_offset(i,8); \
    } \
    static inline uint32_t p##combined_write(const cursor *h, uint32_t i) { \
        return p##sq_write_offset(h,i,8); \
    } \
    static inline uint32_t p##combined_read(const cursor *t, uint32_t i) { \
        return p##cq_read_offset(t,i,8); \
    }
DECLARE(aid_)
DECLARE(rust_)

enum { SAMPLES = 2048, WARMUP = 6, VARIANTS = 6 };
typedef struct { uint32_t ticket; cursor head, tail; } Sample;
static Sample inputs[2][SAMPLES];

static void verify_pair(index_fn *write, index_fn *read) {
    for (unsigned kind = 0; kind < 2; ++kind)
        for (unsigned k = 0; k < SAMPLES; ++k) {
            Sample *x = &inputs[kind][k];
            uint32_t used = x->ticket - x->head;
            uint32_t ready = x->tail - x->ticket;
            uint32_t sq = used < 8 ? 64 + 64*(x->ticket % 8) : 0;
            uint32_t cq = !ready ? 0 : ready > 16 ? 1 : 576 + 32*(x->ticket % 16);
            if (write(&x->head, x->ticket) != sq || read(&x->tail, x->ticket) != cq)
                abort();
        }
}

static void prepare(void) {
    const uint32_t cases[] = {0, 1, 2, 7, 8, 9, 15, 16, 17, UINT32_MAX};
    uint32_t state = 27;
    for (unsigned kind = 0; kind < 2; ++kind)
        for (unsigned i = 0; i < SAMPLES; ++i) {
            state = state * 1664525u + 1013904223u;
            Sample *x = &inputs[kind][i];
            x->ticket = i - SAMPLES/2u;
            x->head = x->ticket - (kind ? cases[(state >> 16) % 10] : state % 8);
            x->tail = x->ticket + (kind ? cases[(state >> 4) % 10] : 1 + state % 16);
        }
    verify_pair(aid_split_write, aid_split_read);
    verify_pair(aid_combined_write, aid_combined_read);
    verify_pair(aid_sq_write_offset__n_8, aid_cq_read_offset__n_8);
    verify_pair(rust_split_write, rust_split_read);
    verify_pair(rust_combined_write, rust_combined_read);
    verify_pair(rust_sq_write_offset__n_8, rust_cq_read_offset__n_8);
}

static uint64_t nanos(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) abort();
    return (uint64_t)ts.tv_sec * 1000000000 + (uint64_t)ts.tv_nsec;
}

/* Instantiate the same C body so inner-loop calls go directly to each variant.
   Only the once-per-block dispatch is indirect. */
#define BENCH(label, p, write, read) \
static __attribute__((noinline,aligned(64))) uint64_t label(unsigned test, uint32_t count) { \
    uint64_t total = 0; \
    if (test < 2) { \
        for (uint32_t i = 0; i < count; ++i) { \
            Sample *x = &inputs[test][i % SAMPLES]; \
            total += ((uint64_t)write(&x->head, x->ticket) << 32) + read(&x->tail, x->ticket); \
        } \
        return total; \
    } \
    uint32_t ticket = 0u - count/2; \
    cursor head = ticket, tail = ticket, ack = ticket, ready = ticket, flags = 0; \
    _Alignas(64) uint64_t row[8] = {0}; \
    uint64_t reply[4] = {0}; \
    for (uint32_t i = 0; i < count; ++i, ++ticket) { \
        uint32_t w = write(&head, ticket); \
        uint64_t tag = ((uint64_t)ticket << 32) | i; \
        if (w != 64 + 64*(ticket % 8) || p##post_notify(row,&tail,ticket+1,tag,9,3,0)) abort(); \
        atomic_thread_fence(memory_order_seq_cst); \
        total += p##need_wakeup(&flags); \
        reply[0] = row[1]; \
        atomic_store_explicit(&head, ticket+1, memory_order_release); \
        atomic_store_explicit(&ready, ticket+1, memory_order_release); \
        uint32_t r = read(&ready, ticket); \
        if (r != 576 + 32*(ticket % 16) || p##accept_cqe(reply,&ack,ticket+1,tag,0,0,0)) abort(); \
        total += w + r; \
    } \
    if (atomic_load(&tail) != ticket || atomic_load(&ack) != ticket) abort(); \
    return total; \
}

BENCH(a, aid_, aid_split_write, aid_split_read)
BENCH(b, aid_, aid_combined_write, aid_combined_read)
BENCH(c, aid_, aid_sq_write_offset__n_8, aid_cq_read_offset__n_8)
BENCH(d, rust_, rust_split_write, rust_split_read)
BENCH(e, rust_, rust_combined_write, rust_combined_read)
BENCH(f, rust_, rust_sq_write_offset__n_8, rust_cq_read_offset__n_8)

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    unsigned rounds = (unsigned)strtoul(argv[1], NULL, 10);
    uint32_t count = (uint32_t)strtoul(argv[2], NULL, 10);
    if (!count || count > (1u<<28) || rounds < 6 || rounds > 512 || rounds % VARIANTS) return 1;
    prepare();
    uint64_t (*const run[])(unsigned, uint32_t) = {a,b,c,d,e,f};
    const unsigned order[VARIANTS] = {0,1,5,2,4,3};
    for (unsigned t = 0; t < 3; ++t) {
        uint64_t expected = 0;
        for (unsigned block = 0; block < rounds + WARMUP; ++block) {
            uint64_t durations[VARIANTS];
            for (unsigned pos = 0; pos < VARIANTS; ++pos) {
                unsigned i = (order[pos] + block) % VARIANTS;
                uint64_t start = nanos();
                uint64_t checksum = run[i](t, count);
                durations[i] = nanos() - start;
                if (!block && !pos) expected = checksum;
                if (checksum != expected || durations[i] == 0) abort();
            }
            if (block >= WARMUP) {
                printf("%u %u %"PRIu64, t, block-WARMUP, expected);
                for (unsigned j = 0; j < VARIANTS; ++j) printf(" %"PRIu64, durations[j]);
                putchar('\n');
            }
        }
    }
    return 0;
}
