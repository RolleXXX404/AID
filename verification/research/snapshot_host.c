/* Two threads call the actual AID function and its writer on a Linux host.
 * A nonzero sentinel distinguishes old data from the early return value. */
#define _GNU_SOURCE
#include "snapshot.h"
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>

enum { OLD = 7, NEW = 42, DELAYS = 64 };
static _Alignas(128) _Atomic uint32_t epoch;
static _Alignas(128) _Atomic uint32_t payload;
static _Alignas(128) _Atomic uint32_t start;
static _Alignas(128) _Atomic uint32_t done;
static uint32_t rounds;
static unsigned writer_cpu;

static void pin(unsigned cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    if (cpu >= CPU_SETSIZE) abort();
    CPU_SET(cpu, &set);
    if (sched_setaffinity(0, sizeof set, &set)) {
        perror("sched_setaffinity");
        abort();
    }
}

static void await(const _Atomic uint32_t *word, uint32_t generation) {
    while (atomic_load_explicit(word, memory_order_acquire) != generation)
        __asm__ volatile ("yield");
}

static void *writer(void *arg) {
    (void)arg;
    pin(writer_cpu);
    for (uint32_t i = 1; i <= rounds; ++i) {
        await(&start, i);
        atomic_store_explicit(&payload, NEW, memory_order_relaxed);
        atomic_store_explicit(&epoch, 1, memory_order_release);
        atomic_store_explicit(&done, i, memory_order_release);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    rounds = (uint32_t)strtoul(argv[1], NULL, 10);
    const unsigned reader_cpu = (unsigned)strtoul(argv[2], NULL, 10);
    writer_cpu = (unsigned)strtoul(argv[3], NULL, 10);
    if (!rounds || rounds > 10000000 || reader_cpu == writer_cpu) return 2;
    pin(reader_cpu);
    if (!atomic_is_lock_free(&epoch) || !atomic_is_lock_free(&payload)) return 3;
    uint32_t counts[DELAYS][3] = {{0}};
    pthread_t peer;
    if (pthread_create(&peer, NULL, writer, NULL)) return 4;
    for (uint32_t i = 1; i <= rounds; ++i) {
        /* No overlapping generations. The previous peer has already finished. */
        atomic_store_explicit(&epoch, 0, memory_order_relaxed);
        atomic_store_explicit(&payload, OLD, memory_order_relaxed);
        atomic_store_explicit(&start, i, memory_order_release);
        const uint32_t delay = (i - 1) % DELAYS;
        for (uint32_t j = 0; j < 8 * delay; ++j) __asm__ volatile ("nop" ::: "memory");
        uint32_t value = snapshot(&epoch, &payload);
        await(&done, i);
        if (value != 0 && value != OLD && value != NEW) abort();
        if (atomic_load_explicit(&epoch, memory_order_relaxed) != 1 ||
            atomic_load_explicit(&payload, memory_order_relaxed) != NEW) abort();
        ++counts[delay][value == 0 ? 0 : (value == OLD ? 1 : 2)];
    }
    if (pthread_join(peer, NULL)) return 5;
    for (unsigned i = 0; i < DELAYS; ++i)
        printf("%u %u %u %u\n", i, counts[i][0], counts[i][1], counts[i][2]);
    return 0;
}
