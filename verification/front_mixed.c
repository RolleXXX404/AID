/* Store input as an array of the declared C type, including the two halo
   cells on each side. The Python caller checks the snapshot and all outputs. */
#include "numbers.h"
#include <stddef.h>
#include <string.h>

enum { WIDTH=240, HEIGHT=120, BORDER=2, STRIDE=WIDTH+2*BORDER };
static _Alignas(64) Aid_Cell cells[(HEIGHT+2*BORDER)*STRIDE];

int load_grid(const void *source, size_t len) {
    if (len != sizeof cells) return 1;
    memcpy(cells, source, len);
    return 0;
}

int check_grid(const void *source, size_t len) {
    return len != sizeof cells || memcmp(cells, source, len) != 0;
}

int sum_grid(unsigned char *out, size_t len) {
    if (len == 0 || len % sizeof(Aid_Totals) != 0) return 1;
    for (size_t block=0; block<len; block+=sizeof(Aid_Totals)) {
        Aid_Totals sums={0};
        for (size_t y=BORDER; y<HEIGHT+BORDER; ++y) {
            for (size_t x=BORDER; x<WIDTH+BORDER; x+=6) {
                if (integrate(&cells[y*STRIDE+x], 6, &sums) != 0) return 2;
            }
        }
        memcpy(out+block, &sums, sizeof sums);
    }
    return 0;
}
