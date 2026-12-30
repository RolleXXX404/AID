/* Independent boundary oracle for the original Tide field update. */
#include "numbers.h"

int test_abi(void) {
    for (unsigned i=0;i<515;i++) {
        uint32_t tick = i==514 ? UINT32_MAX : i;
        Aid_State current = { .tick=tick, .value=UINT32_MAX-tick };
        uint32_t result=bump(&current);
        if(tick<512) {
            if(result!=0 || current.tick!=tick+1 || current.value!=42) return __LINE__;
        } else if(result!=1 || current.tick!=tick || current.value!=UINT32_MAX-tick) {
            return __LINE__;
        }
    }
    return 0;
}
#ifndef __wasm32__
int main(void) {return test_abi();}
#endif
