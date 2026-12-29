/* Synchronous guest adapter. Only the writer gets the new payload. A fresh
   reader has to read every byte of the image from the block device. */
#include "disk.h"
#include "weave.h"
#include "image.h"
#include "machine.h"
#include "relay.h"

#define MUST(v)                                                                                    \
    do {                                                                                           \
        if (!(v))                                                                                  \
            fault(20000 + __LINE__);                                                               \
    } while (0)
typedef uint64_t Sector[64];
static Sector pages[12], decoded[8];
static uint64_t answers[2][256], generations[2];
static Aid_Tx tx;
static _Atomic uint32_t head, tail;
static _Atomic uint64_t ready;
static Aid_CommitNote note;
static Aid_FinalReply final_reply;
static struct {
    uint64_t issued, phase, head, tail, gen, tag;
    uint64_t timeline[14][8]; /* request, reply, transition from complete */
} logbook;
static struct {
    uint64_t generation, data[256];
} restored;

static void copy_words(uint64_t *to, const uint64_t *from, unsigned words) {
    for (unsigned i = 0; i < words; ++i)
        to[i] = from[i];
}

static void parity(Sector *base) {
    for (unsigned i = 0; i < 4; i++) {
        MUST(stripe(base[i + 4], base[(i + 1) % 4], base[(i + 2) % 4], base[(i + 3) % 4]) == 512);
    }
}

static void recover(unsigned bank) {
    uint64_t actual[8], check[8];
    for (unsigned i = 0; i < 12; i++)
        transfer(READ, 12 * bank + i, pages[i]);
    for (unsigned i = 0; i < 8; i++)
        actual[i] = digest(pages[i]);
    for (unsigned j = 8; j < 12; j++) {
        const uint64_t *root = pages[j];
        if (inspect(root, bank) != 0 || root[3] != 2048)
            continue;
        uint64_t live = healthy(root, actual);
        int valid = 1;
        for (unsigned i = 0; i < 4; i++) {
            uint64_t mask = recipe(live, i);
            if (!mask) {
                valid = 0;
                break;
            }
            MUST(mask < 256 && (mask & live) == mask);
            unsigned picks[3], n = 0;
            for (unsigned k = 0; k < 8; k++) {
                if (mask & (1u << k)) {
                    MUST(n < 3);
                    picks[n++] = k;
                }
            }
            if (n == 1)
                copy_words(decoded[i], pages[picks[0]], 64);
            else {
                MUST(n == 3);
                MUST(stripe(decoded[i], pages[picks[0]], pages[picks[1]], pages[picks[2]]) == 512);
            }
        }
        if (!valid)
            continue;
        parity(decoded);
        for (unsigned k = 0; k < 8; k++)
            check[k] = digest(decoded[k]);
        if (healthy(root, check) != 255)
            continue;
        /* For this experiment, reject disagreeing usable catalogues. */
        if (generations[bank])
            MUST(generations[bank] == root[1]);
        for (unsigned k = 0; k < 256; k++) {
            uint64_t value = decoded[k / 64][k % 64];
            if (generations[bank])
                MUST(answers[bank][k] == value);
            answers[bank][k] = value;
        }
        generations[bank] = root[1];
    }
}

static void write_prefix(unsigned mode, const volatile uint64_t *payload) {
    MUST(mode <= 17 && generations[0] == 41 && generations[1] == 0);
    /* Two controls replace a completed FLUSH response with an error. */
    unsigned failed = mode == 16 ? 8 : mode == 17 ? 13 : 14;
    unsigned stop = failed < 14 ? failed + 1 : mode;
    uint64_t gen = successor(generations[0]), sums[8];
    MUST(gen == 42);
    for (unsigned i = 0; i < 256; i++)
        pages[i / 64][i % 64] = payload[i];
    parity(pages);
    for (unsigned i = 0; i < 8; i++)
        sums[i] = digest(pages[i]);
    for (unsigned i = 8; i < 12; i++)
        MUST(catalogue(pages[i], 1, gen, 2048, sums) == 0);
    MUST(start_tx(&tx, 0, 1, 24, (2ull << 32) | 512, 6144) == 0 && tx.bank == 1);
    for (unsigned i = 0; i < stop && i < 14; i++) {
        uint64_t *q = logbook.timeline[i], *r = q + 4;
        uint64_t tag = issue(&tx, i, q);
        MUST(tag == 16 + i && tag == q[0] >> 32);
        if ((uint32_t)q[0] == 4) {
            MUST(q[1] >= 12 && q[1] < 24 && q[2] == 1 && q[3] == (q[1] - 12) * 512);
            transfer(WRITE, q[1], pages[q[3] / 512]);
        } else {
            MUST((uint32_t)q[0] == 5 && !q[1] && !q[2] && !q[3]);
            transfer(FLUSH, 0, NULL);
        }
        r[0] = tag | ((uint64_t)(i == failed) << 32);
        r[1] = 0;
        r[2] = 0;
        q[7] = complete(&tx, r);
        logbook.issued++;
        if (i == failed) {
            uint64_t late[] = {tag, 0, 0};
            MUST(q[7] == 3 && tx.phase == 6);
            MUST(complete(&tx, late) == 5 && tx.phase == 6);
            break;
        }
        MUST(q[7] == (i == 13 ? 2u : (i == 7 || i == 8 || i == 12) ? 1u : 0u));
        if (q[7] == 2) {
            MUST(tx.phase == 5);
            final_reply.status_tag = r[0];
            final_reply.a = r[1];
            final_reply.b = r[2];
            atomic_store_explicit(&ready, tag, memory_order_release);
        }
    }
    if (stop == 15) {
        MUST(deliver(&final_reply, &head, 1, &note, &tail, 1, &ready, 1, gen) == 0);
        MUST(note.gen == 42 && note.tag == 29 && !note.a && !note.b);
    }
    logbook.phase = tx.phase;
    logbook.head = atomic_load_explicit(&head, memory_order_acquire);
    logbook.tail = atomic_load_explicit(&tail, memory_order_acquire);
    logbook.gen = note.gen;
    logbook.tag = note.tag;
    reply(0x21545543, &logbook, sizeof(logbook)); /* CUT! */
}

void snapshot(void) {
    const volatile uint64_t *boot = (const volatile uint64_t *)0x44000000;
    open_test_disk();
    recover(0);
    recover(1);
    if (*boot != 256)
        write_prefix((unsigned)*boot, boot + 1);
    uint64_t selected = winner(generations[0], generations[1]);
    MUST(selected == 1 || selected == 2);
    restored.generation = generations[selected - 1];
    copy_words(restored.data, answers[selected - 1], 256);
    reply(0x44414552, &restored, sizeof(restored)); /* READ */
}
