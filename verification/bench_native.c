/* One identical C11 loop for every variant. No queue syscall is timed here. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef _Atomic uint32_t cursor;
typedef uint64_t size_fn(uint64_t);
typedef uint32_t space_fn(const cursor *, uint32_t, uint32_t);
typedef uint32_t offset_fn(uint32_t, uint32_t);
typedef uint32_t distance_fn(const cursor *, uint32_t);
typedef uint32_t wake_fn(const cursor *);
typedef uint32_t post_fn(uint64_t *, cursor *, uint32_t, uint64_t, uint64_t, uint64_t, uint32_t);
typedef uint32_t take_fn(const uint64_t *, cursor *, uint32_t, uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct {
    size_fn *bytes;
    space_fn *sq_space, *cq_space;
    offset_fn *sq_offset, *cq_offset;
    distance_fn *distance;
    wake_fn *wake;
    post_fn *post;
    take_fn *take;
} Ops;

#define DECLARE(p) \
    extern size_fn p##ring_bytes; \
    extern space_fn p##sq_space, p##cq_space; \
    extern offset_fn p##sq_offset, p##cq_offset; \
    extern distance_fn p##distance; \
    extern wake_fn p##need_wakeup; \
    extern post_fn p##post_notify; \
    extern take_fn p##accept_cqe
#define SET(p) {p##ring_bytes,p##sq_space,p##cq_space,p##sq_offset,p##cq_offset, \
                p##distance,p##need_wakeup,p##post_notify,p##accept_cqe}
DECLARE(unfused_);
DECLARE(aid_);
DECLARE(rust_);
DECLARE(matched_);
static const Ops variants[] = { SET(unfused_), SET(aid_), SET(rust_), SET(matched_) };

enum { LENGTH = 2048, WARMUP = 4 };
static uint32_t valid[LENGTH], mixed[LENGTH];
static const uint32_t accepted[] = {1,2,4,8,16,32,64,128,256};
static const uint32_t invalid[] = {0,3,33,65,255,257,512,0x80000000u,UINT32_MAX};
static uint64_t nanos(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) abort();
    return (uint64_t)ts.tv_sec * 1000000000 + (uint64_t)ts.tv_nsec;
}

static void prepare(void) {
    uint32_t state = 17;
    for (unsigned i = 0; i < LENGTH; ++i) {
        state = state * 1664525u + 1013904223u;
        valid[i] = accepted[(state >> 8) % 9];
        mixed[i] = (state >> 31) ? valid[i] : invalid[(state >> 8) % 9];
    }
    for (unsigned i = 0; i < 4; ++i) {
        const Ops *v = variants + i;
        cursor head = UINT32_MAX, flags = 3, tail = UINT32_MAX, ack = UINT32_MAX;
        uint64_t row[8] = {0}, completion[4] = {11,12,13,14};
        for (unsigned j = 0; j < LENGTH; ++j) {
            uint32_t n = mixed[j];
            int allowed = 0;
            for (unsigned k = 0; k < 9; ++k)
                allowed |= n == accepted[k];
            if (v->bytes(n) != (allowed ? 64 + 128*n : 0) ||
                v->sq_offset(j, n) != (allowed ? 64 + 64*(j%n) : 0) ||
                v->cq_offset(j, n) != (allowed ? 64 + 64*n + 32*(j%(n+n)) : 0) ||
                v->sq_space(&head, 0, n) != (allowed ? n-1 : 0) ||
                v->cq_space(&head, 0, n) != (allowed ? 2*n-1 : 0)) abort();
        }
        if (v->post(row, &tail, 0, 7, 9, 3, 0) || row[0]!=28 || row[1]!=7 ||
            row[2]!=9 || row[3]!=3 || row[4] || row[5] || row[6] || row[7] ||
            atomic_load(&tail) != 0 || v->distance(&tail, UINT32_MAX) != 1 ||
            v->wake(&flags) != 1 || v->take(completion,&ack,0,10,12,13,14) != 1 ||
            atomic_load(&ack)!=UINT32_MAX || v->take(completion,&ack,0,11,12,13,14) ||
            atomic_load(&ack)!=0) abort();
    }
}

static uint64_t run(const Ops *v, unsigned test, uint32_t length) {
    uint64_t sum = 0;
    cursor head = UINT32_MAX - length/2, tail = head, ack = head, flags = 0;
    _Alignas(64) uint64_t row[8] = {0};
    uint64_t completion[4] = {0};
    uint32_t ticket = head;
    if (test < 2) {
        const uint32_t *entries = test == 0 ? valid : mixed;
        for (uint32_t j = 0; j < length; ++j)
            sum += v->bytes(entries[j & (LENGTH-1)]);
    } else if (test < 5) {
        const uint32_t *entries = test == 4 ? mixed : valid;
        for (uint32_t j = 0; j < length; ++j) {
            uint32_t n = test == 2 ? 8 : entries[j & (LENGTH-1)];
            uint32_t next = ticket + (j & 15);
            sum += v->sq_space(&head, next, n);
            sum += v->cq_space(&head, next, n);
            sum += v->sq_offset(j, n);
            sum += v->cq_offset(j, n);
        }
    } else {
        /* Single-threaded snapshots. A separate local completion contains the tag.
           Include the polling fence and actual release stores. No simulated clock. */
        for (uint32_t j = 0; j < length; ++j) {
            uint32_t n = valid[j & (LENGTH-1)];
            uint64_t tag = ((uint64_t)ticket << 32) | j;
            sum += v->sq_space(&head, ticket, n);
            sum += v->sq_offset(ticket, n);
            if (v->post(row, &tail, ticket+1, tag, 9, 3, 0)) abort();
            atomic_thread_fence(memory_order_seq_cst);
            sum += v->wake(&flags);
            completion[0] = row[1];
            atomic_store_explicit(&head, ticket+1, memory_order_release);
            sum += v->distance(&head, ticket);
            sum += v->cq_offset(ticket, n);
            if (v->take(completion, &ack, ticket+1, tag, 0, 0, 0)) abort();
            ++ticket;
        }
        if (atomic_load(&tail) != ticket || atomic_load(&ack) != ticket) abort();
    }
    return sum;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    unsigned rounds = (unsigned)strtoul(argv[1], NULL, 10);
    uint32_t count = (uint32_t)strtoul(argv[2], NULL, 10);
    if (!count || count > (1u<<28) || rounds < 8 || rounds > 512 || rounds % 4) return 1;
    prepare();
    const unsigned order[4] = {0, 1, 3, 2};
    for (unsigned t = 0; t < 6; ++t) {
        uint64_t expected = 0;
        for (unsigned block = 0; block < rounds + WARMUP; ++block) {
            uint64_t durations[4];
            for (unsigned pos = 0; pos < 4; ++pos) {
                unsigned i = (order[pos] + block) % 4;
                uint64_t start = nanos();
                uint64_t checksum = run(variants + i, t, count);
                durations[i] = nanos() - start;
                if (block == 0 && pos == 0) expected = checksum;
                if (checksum != expected || durations[i] == 0) abort();
            }
            if (block >= WARMUP)
                printf("%u %u %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
                       t, block-WARMUP, expected, durations[0], durations[1], durations[2], durations[3]);
        }
    }
    return 0;
}
