// The only input is the room, channel mask and tape. No source coordinates.
#include "wave.h"
#include "gate.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

enum { W = 256, H = 160, STRIDE = W + 2, SIZE = (H + 2) * STRIDE,
       MICS = 2 * (W + H), FRAMES = 641 };
static uint32_t planes[2][SIZE], wall[SIZE], tape[FRAMES * MICS];
static uint8_t active[MICS];
static size_t edge[MICS], near[MICS];

_Static_assert(sizeof(tape) == Aid_const_BYTES, "recording size");
_Static_assert(4 * MICS == Aid_const_PITCH, "frame pitch");

static size_t cell(int x, int y) {
    return (size_t)((y + 1) * STRIDE + x + 1);
}

static void perimeter(void) {
    size_t i = 0;
    for (int x = 0; x < W; ++x) { edge[i] = cell(x,-1); near[i++] = cell(x,0); }
    for (int y = 0; y < H; ++y) { edge[i] = cell(W,y); near[i++] = cell(W-1,y); }
    for (int x = W-1; x >= 0; --x) { edge[i] = cell(x,H); near[i++] = cell(x,H-1); }
    for (int y = H-1; y >= 0; --y) { edge[i] = cell(-1,y); near[i++] = cell(0,y); }
    assert(i == MICS);
}

static Aid_Replay accept(void) {
    Aid_Take src = { .id = 17, .base = (uintptr_t)tape };
    Aid_Replay cmd;
    Aid_Audit log = {99, 31};
    memset(&cmd, 0xa5, sizeof(cmd));
    const Aid_Replay saved = cmd;
    _Atomic uint32_t head = UINT32_MAX, tail = 4, audit = 10;
    _Atomic uint32_t generation = src.id, available = sizeof(tape) - 1;
    // Reject the same recording one byte short, then retry across head rollover.
    Aid_Arm status = arm(&src, &head, 0, &cmd, &tail, 5, &log, &audit, 11,
                         &generation, &available);
    assert(status == Aid_Arm_Short);
    assert(head == UINT32_MAX && tail == 4 && audit == 10);
    assert(memcmp(&saved, &cmd, sizeof(cmd)) == 0 && log.id == 99 && log.bytes == 31);
    available = sizeof(tape);
    status = arm(&src, &head, 0, &cmd, &tail, 5, &log, &audit, 11,
                 &generation, &available);
    assert(status == Aid_Arm_Ok);
    assert(head == 0 && tail == 5 && audit == 11);
    assert(log.id == src.id && log.bytes == sizeof(tape) && cmd.id == src.id);
    assert(cmd.frames == FRAMES && cmd.pitch == MICS * sizeof(*tape));
    assert(cmd.last == (uintptr_t)&tape[(FRAMES - 1) * MICS]);
    for (size_t i = 0; i < sizeof(cmd.aid_gap_20); ++i) assert(cmd.aid_gap_20[i] == 0);
    return cmd;
}

int main(void) {
    if (fread(wall, sizeof(wall), 1, stdin) != 1 ||
        fread(active, sizeof(active), 1, stdin) != 1 ||
        fread(tape, sizeof(tape), 1, stdin) != 1) return 1;
    perimeter();
    const Aid_Replay cmd = accept();
    const uint32_t *frame = (const uint32_t *)(uintptr_t)cmd.last;
    uint32_t *now = planes[0], *past = planes[1];
    for (size_t i = 0; i < SIZE; ++i) now[i] = past[i] = Aid_const_ZERO;
    for (size_t k = 0; k < MICS; ++k) if (active[k]) now[edge[k]] = frame[k];
    for (uint32_t t = 1; t < cmd.frames; ++t) {
        frame -= cmd.pitch / sizeof(*frame);
        for (int y = 0; y < H; ++y) for (int x = 0; x < W; x += 32) {
            const size_t i = cell(x,y);
            advance(past+i, now+i-STRIDE, now+i-1, now+i+STRIDE, wall+i);
        }
        for (size_t k = 0; k < MICS; ++k) {
            const size_t a = edge[k], b = near[k];
            past[a] = active[k] ? frame[k] : absorb(now[a], now[b], past[b]);
        }
        uint32_t *swap = now;
        now = past;
        past = swap;
    }
    assert(frame == tape);
    Aid_Focus focus = { Aid_const_ZERO, 0 };
    for (int y = 0; y < H; ++y) for (int x = 0; x < W; x += 4)
        peak(now + cell(x,y), (y * W + x) / 4, &focus);
    return fwrite(&focus, sizeof(focus), 1, stdout) != 1 ||
           fwrite(now, sizeof(planes[0]), 1, stdout) != 1;
}
