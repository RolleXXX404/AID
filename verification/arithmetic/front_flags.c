/* Compare the same physical cell and flux layouts through all four entry points. */
#if defined(TIMING)
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <time.h>
#endif
#include "faces.h"

enum { W = 240, H = 120, PAD = 2, ROW = W + 2 * PAD };
extern const Aid_Cell grid[ROW * (H + 2 * PAD)];
_Static_assert(sizeof(Aid_Cell) == 9 * sizeof(grid[0].rho), "grid word layout");
_Static_assert(sizeof(Aid_Flux) == 5 * sizeof(grid[0].rho), "flux word layout");

typedef uint32_t (*Kernel)(const Aid_Cell *, const Aid_Cell *, const Aid_Cell *,
                           const Aid_Cell *, uint32_t, uint32_t, Aid_Flux *);

static int equal(const Aid_Flux *a, const Aid_Flux *b) {
    const unsigned char *x = (const unsigned char *)a;
    const unsigned char *y = (const unsigned char *)b;
    for (unsigned j = 0; j < sizeof *a; j++)
        if (x[j] != y[j]) return 0;
    return 1;
}

static unsigned mutations;

static uint32_t call(Kernel fn, const Aid_Cell *a, unsigned axis, unsigned mode, Aid_Flux *dst) {
    int step = axis ? ROW : 1;
    return fn(a - step, a, a + step, a + 2 * step, axis, mode, dst);
}

static const Aid_Cell *left(unsigned x, unsigned y, unsigned axis) {
    return grid + (y + PAD) * ROW + (x + PAD) - (axis ? ROW : 1);
}

int test_abi(void) {
    /* Each edit argument must be initialized and disjoint, even on the first call. */
    static Aid_Flux ref, direct, flag, choice, bad;
    mutations = 0;
    for (unsigned mode = 0; mode <= 2; mode++)
        for (unsigned axis = 0; axis < 2; axis++)
            for (unsigned y = 0; y < H + axis; y++)
                for (unsigned x = 0; x < W + 1 - axis; x++) {
                    const Aid_Cell *a = left(x, y, axis);
                    if (call(face, a, axis, mode, &ref)) return __LINE__;
                    if (call(face_direct, a, axis, mode, &direct) || !equal(&ref, &direct)) return __LINE__;
                    if (call(face_flag, a, axis, mode, &flag) || !equal(&ref, &flag)) return __LINE__;
                    if (call(face_choice, a, axis, mode, &choice) || !equal(&ref, &choice)) return __LINE__;
                    if (call(face_bad, a, axis, mode, &bad)) return __LINE__;
                    if (!equal(&ref, &bad)) {
                        if (mode != 2) return __LINE__;
                        mutations++;
                    }
                }
    return mutations ? 0 : __LINE__;
}

#ifdef TIMING
static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) return 0;
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

int main(void) {
    int result = test_abi();
    if (result) return result;
    printf("%u\n", mutations);
    Kernel variants[] = {face, face_direct, face_flag, face_choice};
    for (unsigned round = 0; round < SAMPLES + 4; round++)
        for (unsigned mode = 0; mode < 3; mode++)
            for (unsigned turn = 0; turn < 4; turn++) {
                /* Rotate the four positions, reversing order every four rounds. */
                unsigned which = (round + ((round & 4) ? 3 - turn : turn)) % 4;
                Kernel kernel = variants[which];
                Aid_Flux value = {0};
                uint32_t status = 0;
                uint64_t start = now();
                for (unsigned axis = 0; axis < 2; axis++)
                    for (unsigned y = 0; y < H + axis; y++)
                        for (unsigned x = 0; x < W + 1 - axis; x++) {
                            status |= call(kernel, left(x, y, axis), axis, mode, &value);
                        }
                uint64_t end = now();
                if (status || start == 0 || end <= start) return __LINE__;
                if (round >= 4)
                    printf("%u %u %u %llu\n", round - 4, mode, which, (unsigned long long)(end - start));
            }
    return 0;
}
#elif !defined(__wasm32__)
int main(void) { return test_abi(); }
#endif
