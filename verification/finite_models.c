/* Independent enumeration of the complete small state and command domain. */
#include "finite.h"

int test_abi(void) {
    unsigned cases = 0, rejected_edges = 0;
    for (unsigned t = 0; t <= 4; ++t)
    for (unsigned saved = 0; saved <= 4; ++saved)
    for (unsigned credits = 0; credits <= 2; ++credits)
    for (unsigned choice = 0; choice < 4; ++choice)
    for (unsigned bug = 0; bug < 2; ++bug) {
        const uint32_t action = choice == 3 ? 0xffffffffu : choice;
        const Aid_Progress a = {.turn=t, .saved=saved, .credits=credits};
        Aid_Progress b = a;
        const unsigned forward = action == 0 && t < 4;
        const unsigned rewind = action == 1 && saved < t && credits != 0;
        const unsigned accepted = forward || rewind;
        const unsigned result = bug ? refund(&b, action) : play(&b, action);
        if (result != !accepted) return __LINE__;
        if (b.turn != (forward ? t+1 : rewind ? saved : t)) return __LINE__;
        if (b.saved != (forward ? t : saved)) return __LINE__;
        if (b.credits != credits - (rewind && !bug)) return __LINE__;
        if (ordered(&a) != (saved > t) || done(&a) != (t == 4)) return __LINE__;
        if (accepted) {
            unsigned bad = payment(&a, action, &b);
            if (bad != (rewind && bug ? 3u : 0u)) return __LINE__;
            rejected_edges += bad != 0;
        }
        ++cases;
    }
    return cases == 600 && rejected_edges == 20 ? 0 : __LINE__;
}

#ifndef __wasm32__
int main(void) { return test_abi(); }
#endif
