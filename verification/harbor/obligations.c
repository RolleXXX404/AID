/* Independent, finite state/command oracle. Source records come from the closed
 * graph. All expectations for the negative controls use input fields only. */
#include "port.h"
#include "table.h"

enum { CORRECT, BLIND_REPLY, MISSING_MARK, EARLY_ACK, IMPLEMENTATIONS };

static int equal(const Aid_Pier *a, const Aid_Pier *b) {
    return a->head == b->head && a->tail == b->tail && a->phase == b->phase &&
           a->stamp == b->stamp && a->left == b->left && a->right == b->right &&
           a->amber == b->amber && a->mint == b->mint && a->blue == b->blue;
}

static int seen(const Aid_Pier *p) {
    for (unsigned j = 0; j < STATE_COUNT; ++j) {
        if (equal(p, &vertices[j])) return 1;
    }
    return 0;
}

static uint32_t step(unsigned which, Aid_Pier *p, uint32_t op) {
    switch (which) {
    case CORRECT: return operate(p, op);
    case BLIND_REPLY: return blind(p, op);
    case MISSING_MARK: return gap(p, op);
    case EARLY_ACK: return premature(p, op);
    }
    return UINT32_MAX;
}

int test_abi(void) {
    unsigned differences[IMPLEMENTATIONS] = {0};
    unsigned undetected[IMPLEMENTATIONS] = {0};
    unsigned rejected = 0;
    for (unsigned i = 0; i < STATE_COUNT; ++i) {
        const Aid_Pier *a = &vertices[i];
        if (a->head < 1 || a->head > 4 || a->tail < 1 || a->tail > 3) return __LINE__;
        for (unsigned j = 0; j < ACTION_COUNT; ++j) {
            uint32_t op = commands[j], to = successors[i][j];
            if (to > STATE_COUNT || available(a, op) != (uint32_t)(to != 0)) return __LINE__;
            uint32_t ticket = op == Aid_Op_ReturnL ? a->left :
                              op == Aid_Op_ReturnR ? a->right : a->head;
            int stale = ticket && ticket != a->head;
            int open = a->head <= a->tail;
            int marked = a->stamp == a->head;
            for (unsigned mode = 0; mode < IMPLEMENTATIONS; ++mode) {
                Aid_Pier b = *a;
                uint32_t status = step(mode, &b, op);
                if (!to) {
                    if (status != 1 || !equal(&b, a)) return __LINE__;
                    ++rejected;
                    continue;
                }
                if (status != 0) return __LINE__;
                const Aid_Pier *correct = &vertices[to-1];
                Aid_Pier expected = *correct;
                int wrong = stale && open &&
                    (mode == BLIND_REPLY || (mode == EARLY_ACK && marked));
                int lost = mode == MISSING_MARK && op == Aid_Op_Lift && !marked;
                if (stale) {
                    Aid_Pier drained = *a;
                    if (op == Aid_Op_ReturnL) drained.left = 0;
                    else drained.right = 0;
                    if (!equal(&drained, correct)) return __LINE__;
                }
                if (wrong) {
                    expected.head = a->head + 1;
                    expected.phase = Aid_const_IDLE;
                    expected.stamp = 0;
                }
                if (lost) expected.stamp = a->stamp;
                if (!equal(&b, &expected)) return __LINE__;
                if (reply_identity(a, op, &b) != (wrong ? 3u : 0u)) return __LINE__;
                if (lift_recorded(a, op, &b) != (lost ? 1u : 0u)) return __LINE__;
                if (fifo(&b) || possible(&b) || conservation(a, op, &b) || progress(a, op, &b))
                    return __LINE__;
                uint32_t law = inventory(&b);
                if (law != (wrong && !marked ? 2u : 0u)) return __LINE__;
                if (!equal(&b, correct)) {
                    ++differences[mode];
                    if (!law && seen(&b)) ++undetected[mode];
                }
            }
        }
    }
    if (rejected != 2800 * IMPLEMENTATIONS) return __LINE__;
    if (differences[CORRECT] || differences[BLIND_REPLY] != 152 ||
        differences[MISSING_MARK] != 20 || differences[EARLY_ACK] != 112) return __LINE__;
    if (undetected[CORRECT] || undetected[BLIND_REPLY] != 112 ||
        undetected[MISSING_MARK] || undetected[EARLY_ACK] != 112) return __LINE__;
    return 0;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
