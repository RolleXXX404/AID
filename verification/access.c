/* Included declarations are emitted from the checked AID module. */
#include <stdatomic.h>
#include <stdint.h>

typedef uint32_t fixed(const _Atomic uint32_t *, uint32_t);
typedef struct {
    uint32_t entries;
    fixed *write;
    fixed *read;
} Access;
#define CASE(n) {n, sq_write_offset__n_##n, cq_read_offset__n_##n}
static const Access cases[] = {
    CASE(1), CASE(2), CASE(4), CASE(8), CASE(16),
    CASE(32), CASE(64), CASE(128), CASE(256)
};

int main(void) {
    _Atomic uint32_t head = 0, tail = 0;
    for (uint32_t n = 0; n <= 512; ++n) {
        unsigned valid = 0;
        for (unsigned j = 0; j < 9; ++j) valid |= n == cases[j].entries;
        if (!valid && (sq_write_offset(&head, 0, n) || cq_read_offset(&tail, 1, n))) return 1;
    }
    unsigned count = 0;
    for (unsigned j = 0; j < 9; ++j) {
        Access a = cases[j];
        uint32_t n = a.entries;
        const uint32_t distances[] = {0, 1, n-1, n, n+1, 2*n, 2*n+1, UINT32_MAX};
        for (uint32_t i = 0; i < 2048; ++i) {
            uint32_t ticket = i - 1024u;
            uint32_t delta = distances[(i*5 + i/8) % 8];
            atomic_store_explicit(&head, ticket - delta, memory_order_release);
            atomic_store_explicit(&tail, ticket + delta, memory_order_release);
            uint32_t sq = delta < n ? 64 + 64*(ticket % n) : 0;
            uint32_t cq = !delta ? 0 : delta > 2*n ? 1 : 64 + 64*n + 32*(ticket % (2*n));
            if (sq_write_offset(&head, ticket, n) != sq || a.write(&head, ticket) != sq) return 2;
            if (cq_read_offset(&tail, ticket, n) != cq || a.read(&tail, ticket) != cq) return 3;
            if (head != ticket - delta || tail != ticket + delta) return 4;
            ++count;
        }
    }
    return count == 18432 ? 0 : 5;
}
