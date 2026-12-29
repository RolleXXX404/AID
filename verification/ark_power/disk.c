/* QEMU virt only, modern virtio-mmio and a single synchronous split queue.
   These hardcoded physical addresses and polling rules are for this guest. */
#include "disk.h"

enum { N = 8, NEXT = 1, WRITABLE = 2 };
struct descriptor {
    uint64_t addr;
    uint32_t len;
    uint16_t flags, next;
};
struct incoming {
    uint32_t id, bytes;
};
static volatile struct descriptor desc[N] __attribute__((aligned(16)));
static volatile struct {
    uint16_t flags, index, slots[N], event;
} avail __attribute__((aligned(4)));
static volatile struct {
    uint16_t flags, index;
    struct incoming slots[N];
    uint16_t event;
} used __attribute__((aligned(8)));
static volatile struct {
    uint32_t op, reserved;
    uint64_t sector;
} header;
static volatile uint8_t result;
static uint16_t submitted;
static volatile uint32_t *device;
_Static_assert(sizeof(desc[0]) == 16 && sizeof(header) == 16, "descriptor layout");

static void transmit(uint8_t value) {
    volatile uint32_t *uart = (volatile uint32_t *)0x09000000;
    while (uart[0x18 / 4] & (1u << 5)) {
    }
    uart[0] = value;
}

static void send(const void *src, size_t n) {
    const unsigned char *p = src;
    while (n--)
        transmit(*p++);
}

_Noreturn void reply(uint32_t magic, const void *data, uint32_t size) {
    send(&magic, sizeof(magic));
    send(&size, sizeof(size));
    send(data, size);
    for (;;)
        __asm__ volatile("wfe");
}

_Noreturn void fault(uint32_t where) { reply(0x4c494146, &where, sizeof(where)); /* FAIL */ }

#define MUST(v)                                                                                    \
    do {                                                                                           \
        if (!(v))                                                                                  \
            fault(10000 + __LINE__);                                                               \
    } while (0)
#define REG(n) (device[(n) / 4])

static void sync_io(void) { __asm__ volatile("dmb sy" ::: "memory"); }

static void queue_pointer(unsigned offset, const volatile void *p) {
    const uintptr_t a = (uintptr_t)p;
    REG(offset) = (uint32_t)a;
    REG(offset + 4) = (uint32_t)(a >> 32);
}

void open_test_disk(void) {
    for (uintptr_t i = 0; i < 32; ++i) {
        volatile uint32_t *slot = (volatile uint32_t *)(0x0a000000 + i * 512);
        if (slot[0] == 0x74726976 && slot[2] == 2) {
            MUST(!device && slot[1] == 2);
            device = slot;
        }
    }
    MUST(device);
    REG(0x70) = 0;
    sync_io();
    MUST(REG(0x70) == 0);
    REG(0x70) = 1;
    REG(0x70) = 3;
    REG(0x14) = 1;
    MUST(REG(0x10) & 1); /* VERSION_1 */
    REG(0x14) = 0;
    uint32_t features = REG(0x10);
    MUST((features & (1u << 9)) && !(features & (1u << 5))); /* FLUSH, writable */
    REG(0x24) = 0;
    REG(0x20) = 1u << 9;
    REG(0x24) = 1;
    REG(0x20) = 1;
    REG(0x70) = 11;
    sync_io();
    MUST(REG(0x70) == 11 && REG(0x100) == 26 && REG(0x104) == 0);
    REG(0x30) = 0;
    MUST(REG(0x34) >= N && REG(0x44) == 0);
    REG(0x38) = N;
    queue_pointer(0x80, desc);
    queue_pointer(0x90, &avail);
    queue_pointer(0xa0, &used);
    sync_io();
    REG(0x44) = 1;
    REG(0x70) = 15;
    sync_io();
    MUST(REG(0x70) == 15);
}

static void describe(unsigned i, const volatile void *addr, uint32_t bytes, uint16_t flags) {
    desc[i].addr = (uintptr_t)addr;
    desc[i].len = bytes;
    desc[i].flags = flags;
    desc[i].next = (uint16_t)(i + 1);
}

void transfer(unsigned op, uint64_t sector, uint64_t page[64]) {
    MUST(op == READ || op == WRITE || op == FLUSH);
    MUST(op == FLUSH ? (sector == 0 && !page) : (sector < 24 && page));
    MUST(op != WRITE || sector >= 12);
    header.op = op;
    header.reserved = 0;
    /* The test partition is between two sentinel sectors. */
    header.sector = op == FLUSH ? 0 : 1 + sector;
    result = 0xff;
    describe(0, &header, 16, NEXT);
    if (op != FLUSH)
        describe(1, page, 512, NEXT | (op == READ ? WRITABLE : 0));
    describe(op == FLUSH ? 1 : 2, &result, 1, WRITABLE);
    uint16_t slot = submitted % N;
    avail.slots[slot] = 0;
    sync_io();
    avail.index = ++submitted;
    sync_io();
    REG(0x50) = 0;
    sync_io();
    for (unsigned count = 0; used.index != submitted; ++count) {
        MUST(count < 50000000);
    }
    sync_io();
    MUST(used.slots[slot].id == 0 && used.slots[slot].bytes == (op == READ ? 513u : 1u));
    MUST(result == 0);
    REG(0x64) = REG(0x60);
    sync_io();
}
