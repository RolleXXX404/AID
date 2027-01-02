#include "paint.h"

enum { WIDTH = 384, HEIGHT = 216, WORDS = WIDTH * HEIGHT };
static uint32_t pixels[WORDS+2];

int test_abi(void) {
    pixels[0] = 0x12345678;
    pixels[WORDS+1] = 0x9abcdef0;
    if (paint(pixels+1) != 0) return 1;
    if (pixels[0] != 0x12345678 || pixels[WORDS+1] != 0x9abcdef0) return 2;
    for (unsigned y = 0; y < HEIGHT; ++y) {
        for (unsigned x = 0; x < WIDTH; ++x) {
            uint32_t want = 0xff000000u | (((x ^ y) & 255) << 16) | (y << 8) | (x & 255);
            if (pixels[1 + x + WIDTH*y] != want) return 3;
        }
    }
    return 0;
}

int main(void) {return test_abi();}
