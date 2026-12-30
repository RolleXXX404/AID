/* Read-only observer of the public, serial hub API. The scheduler is linked
   from the unmodified external source. No pointers survive a step. */
#include "hub.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CELL, STATE, GOAL, POWER, DELIVERED, WAIT, PREV, MOVES };
enum { CARRY = 1, LOADING = 3, TICKS = 10000 };
typedef U Rows[MAX_ROBOTS][8];
static Rows snapshot[3];
static U distance_to[8][CELLS], docks[8], duration[TICKS + 1], since[MAX_ROBOTS];
static int found;

#define REQUIRE(test) do { if (!(test)) { fprintf(stderr,"invariant at %d\n",__LINE__); exit(1); } } while (0)

static void distances(void) {
    U wall[CELLS], queue[CELLS];
    memcpy(wall, hub_walls(), sizeof wall);
    memcpy(docks, hub_docks(), sizeof docks);
    for (U goal = 0; goal < 8; ++goal) {
        U *dist = distance_to[goal], front = 0, back = 1;
        for (U p = 0; p < CELLS; ++p) dist[p] = CELLS;
        queue[0] = docks[goal];
        dist[queue[0]] = 0;
        while (front < back) {
            U cell = queue[front++];
            U options[4] = {cell - WIDTH, cell + WIDTH,
                            cell % WIDTH ? cell - 1 : CELLS,
                            cell % WIDTH == WIDTH - 1 ? CELLS : cell + 1};
            for (U i = 0; i < 4; ++i) {
                U q = options[i];
                if (q < CELLS && !wall[q] && dist[q] == CELLS) {
                    dist[q] = dist[cell] + 1;
                    queue[back++] = q;
                }
            }
        }
        for (U p = 0; p < CELLS; ++p) REQUIRE(wall[p] || dist[p] < CELLS);
    }
}

static U quantile(U count, U percent) {
    U left = (count * percent + 99) / 100;
    for (U i = 0; i <= TICKS; ++i) {
        if (duration[i] >= left) return i;
        left -= duration[i];
    }
    exit(2);
}

static void witness(U n, U seed, U layout, U at, U bot) {
    printf("{\"witness\":true,\"n\":%u,\"seed\":%u,\"layout\":%u,\"at\":%u,\"id\":%u,\"frames\":[",
           n, seed, layout, at, bot);
    for (U step = 0; step < 3; ++step) {
        U (*frame)[8] = snapshot[(at + step) % 3];
        printf("%s[", step ? "," : "");
        for (U i = 0; i < n; ++i) {
            printf("%s[", i ? "," : "");
            for (U j = 0; j < 8; ++j) printf("%s%u", j ? "," : "", frame[i][j]);
            printf("]");
        }
        printf("]");
    }
    puts("]}");
    found = 1;
}

static void trial(U n, U seed, U layout) {
    REQUIRE(n && n <= MAX_ROBOTS && hub_reset(n, seed, layout));
    distances();
    memset(duration, 0, sizeof duration);
    memset(since, 0, sizeof since);
    memcpy(snapshot[0], hub_bots(), n * sizeof snapshot[0][0]);
    U started = 0, completed = 0, carrying = 0, no_progress = 0, still = 0, cycles = 0;
    U moves = 0, blocked = 0, conflicts = 0, max_wait = 0, elapsed = 0;
    for (U tick = 1; tick <= TICKS; ++tick) {
        REQUIRE(hub_step());
        const U *stats = hub_stats();
        REQUIRE(stats[0] == tick && stats[1] == n);
        moves += stats[4];
        blocked += stats[5];
        conflicts += stats[8];
        U (*now)[8] = snapshot[tick % 3];
        memcpy(now, hub_bots(), n * sizeof now[0]);
        for (U i = 0; i < n; ++i) {
            const U *a = snapshot[(tick - 1) % 3][i], *b = now[i];
            REQUIRE(a[GOAL] < 8 && a[CELL] < CELLS && b[CELL] < CELLS);
            if (max_wait < b[WAIT]) max_wait = b[WAIT];
            if (since[i]) {
                ++elapsed;
                const U *dist = distance_to[a[GOAL]];
                REQUIRE(a[GOAL] >= 4);
                if (a[CELL] == b[CELL]) {
                    ++still;
                } else {
                    ++carrying;
                    if (dist[b[CELL]] >= dist[a[CELL]]) {
                        REQUIRE(a[WAIT] >= 3);
                        ++no_progress;
                    }
                    if (tick >= since[i] + 2) {
                        const U *prev = snapshot[(tick - 2) % 3][i];
                        if (prev[CELL] == b[CELL] && prev[STATE] == CARRY &&
                            a[STATE] == CARRY && b[STATE] == CARRY &&
                            prev[GOAL] == b[GOAL] && dist[a[CELL]] > dist[b[CELL]]) {
                            ++cycles;
                            if (!found) witness(n, seed, layout, tick - 2, i);
                        }
                    }
                }
            }
            if (b[DELIVERED] != a[DELIVERED]) {
                REQUIRE(b[DELIVERED] == a[DELIVERED] + 1 && since[i] && a[STATE] == CARRY);
                REQUIRE(a[CELL] == docks[a[GOAL]]);
                ++duration[tick - since[i]];
                ++completed;
                since[i] = 0;
            } else if (a[STATE] == LOADING && b[STATE] == CARRY) {
                REQUIRE(!since[i]);
                since[i] = tick;
                ++started;
            }
        }
        REQUIRE(stats[6] == completed);
    }
    U pending = 0, age = 0, used = 0;
    for (U i = 0; i < n; ++i) if (since[i]) {
        ++pending;
        used += TICKS - since[i];
        if (age < TICKS - since[i]) age = TICKS - since[i];
    }
    for (U t = 0; t <= TICKS; ++t) used += t * duration[t];
    REQUIRE(started == completed + pending && used == elapsed && elapsed == still + carrying);
    printf("{\"n\":%u,\"seed\":%u,\"layout\":%u,\"moves\":%u,\"blocked\":%u,"
           "\"conflicts\":%u,\"max_wait\":%u,\"started\":%u,\"deliveries\":%u,"
           "\"unfinished\":%u,\"oldest\":%u,\"p50\":%u,\"p95\":%u,"
           "\"cargo_moves\":%u,\"stationary\":%u,\"nondecreasing\":%u,\"roundtrips\":%u}\n",
           n, seed, layout, moves, blocked, conflicts, max_wait, started, completed, pending, age,
           quantile(completed,50),quantile(completed,95),carrying,still,no_progress,cycles);
    fflush(stdout);
}

int main(void) {
    U n, seed, layout;
    while (scanf("%u%u%u", &n, &seed, &layout) == 3) trial(n, seed, layout);
    return 0;
}
