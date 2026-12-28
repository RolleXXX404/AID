/* C11 caller for the generated protocol interfaces. */
#include <stddef.h>
#include <stdint.h>
#include <stdatomic.h>

_Static_assert(sizeof(Aid_Input) == 16 && sizeof(Aid_Output) == 32, "protocol record sizes");
_Static_assert(offsetof(Aid_Output, kind) == 0 && offsetof(Aid_Output, tag) == 8,
               "kind and tag");
_Static_assert(offsetof(Aid_Output, flags) == 16 && offsetof(Aid_Output, value) == 24,
               "flags and payload");
_Static_assert(Aid_const_FLAG == 17 && Aid_Kind_Data == 16 && Aid_Kind_Notice == 17,
               "constant declarations");
#define REQUIRE(cond) do { if (!(cond)) return __LINE__; } while (0)

static int dispatch_case(uint64_t tag, uint64_t value, uint64_t expected, Aid_Kind mode) {
    Aid_Input input = {tag, value};
    _Alignas(64) struct { uint64_t left; Aid_Output row; uint64_t right; } dest;
    unsigned char *bytes = (unsigned char *)&dest.row;
    for (size_t i = 0; i < sizeof dest.row; ++i) bytes[i] = 0xa5;
    dest.left = UINT64_MAX;
    dest.right = 0x1122334455667788ull;
    _Atomic uint32_t head = UINT32_MAX;
    _Atomic uint32_t tail = 41;
    Aid_Status result = dispatch(&input, &head, 0, &dest.row, &tail, 42, expected, mode);
    REQUIRE(Aid_valid_Status(result));
    REQUIRE(input.tag == tag && input.value == value);
    REQUIRE(dest.left == UINT64_MAX && dest.right == 0x1122334455667788ull);
    if (tag != expected || value == UINT64_MAX) {
        REQUIRE(result == (tag != expected ? Aid_Status_WrongTag : Aid_Status_Overflow));
        REQUIRE(atomic_load(&head) == UINT32_MAX && atomic_load(&tail) == 41);
        for (size_t i = 0; i < sizeof dest.row; ++i) REQUIRE(bytes[i] == 0xa5);
    } else {
        REQUIRE(result == Aid_Status_Ok);
        REQUIRE(atomic_load(&head) == 0 && atomic_load(&tail) == 42);
        REQUIRE(dest.row.kind == mode && dest.row.tag == tag && dest.row.value == value+1);
        REQUIRE(dest.row.flags == (mode == Aid_Kind_Notice ? 17u : 0u));
        for (size_t i = 0; i < 4; ++i) REQUIRE(bytes[4+i] == 0 && bytes[20+i] == 0);
    }
    return 0;
}

static int relay_case(uint64_t tag, uint64_t count, uint64_t expected) {
    Aid_Event input = {tag, count};
    Aid_Event output = {73, 99};
    _Atomic uint32_t head = UINT32_MAX, tail = 17;
    Aid_Relay result = relay(&input, &head, 0, &output, &tail, 18, expected);
    REQUIRE(Aid_valid_Relay(result));
    REQUIRE(input.tag == tag && input.count == count);
    if (tag != expected || count == UINT64_MAX) {
        REQUIRE(result == (tag != expected ? Aid_Relay_Stale : Aid_Relay_Overflow));
        REQUIRE(output.tag == 73 && output.count == 99);
        REQUIRE(atomic_load(&head) == UINT32_MAX && atomic_load(&tail) == 17);
    } else {
        REQUIRE(result == Aid_Relay_Ok && output.tag == expected && output.count == count+1);
        REQUIRE(atomic_load(&head) == 0 && atomic_load(&tail) == 18);
    }
    return 0;
}

static int fanout_case(uint64_t tag, uint32_t flags, uint32_t kind, uint64_t expected) {
    REQUIRE(Aid_valid_Priority(kind));
    Aid_Inbound src = {tag, kind, flags};
    Aid_Delivery dst = {0x1234, 17, 18};
    Aid_Audit log = {0x5678, 19, Aid_Priority_Normal};
    _Atomic uint32_t head = UINT32_MAX, delivered = 1, recorded = 23;
    Aid_FanoutResult result = fanout(&src, &head, 0, &dst, &delivered, 2,
                                     &log, &recorded, 24, expected);
    REQUIRE(Aid_valid_FanoutResult(result));
    REQUIRE(src.tag == tag && src.kind == kind && src.flags == flags);
    if (tag != expected || flags > 255) {
        REQUIRE(result == (tag != expected ? Aid_FanoutResult_WrongTag
                                           : Aid_FanoutResult_UnsupportedFlags));
        REQUIRE(head == UINT32_MAX && delivered == 1 && recorded == 23);
        REQUIRE(dst.tag == 0x1234 && dst.lane == 17 && dst.flags == 18);
        REQUIRE(log.tag == 0x5678 && log.lane == 19 && log.kind == 0);
    } else {
        REQUIRE(result == 20 && head == 0 && delivered == 2 && recorded == 24);
        REQUIRE(dst.tag == tag && dst.lane == (kind ? 4u : 2u) && dst.flags == flags);
        REQUIRE(log.tag == tag && log.lane == dst.lane && log.kind == kind);
    }
    return 0;
}

int main(void) {
    const uint64_t edge[] = {0, 1, 0xffffffffu, 1ull<<32, 1ull<<63, UINT64_MAX-1, UINT64_MAX};
    const uint32_t bounds[] = {0, 1, 4095, 4096, 4097, UINT32_MAX};
    REQUIRE(Aid_valid_Kind(16) && Aid_valid_Kind(17) && !Aid_valid_Kind(0));
    REQUIRE(!Aid_valid_Status(UINT32_MAX) && !Aid_valid_Relay(3));
    REQUIRE(Aid_const_LIMIT == 4096u);
    const uint32_t flags[] = {0, 1, 254, 255, 256, UINT32_MAX};
    REQUIRE(!Aid_valid_Priority(2) && Aid_FanoutResult_Ok == 20);
    for (unsigned i = 0; i < 6; ++i)
        for (unsigned kind = 0; kind < 2; ++kind)
            for (unsigned high = 0; high < 2; ++high)
                for (unsigned wrong = 0; wrong < 2; ++wrong) {
                    uint64_t tag = high ? UINT64_MAX : 0;
                    int result = fanout_case(tag, flags[i], kind, tag ^ wrong);
                    if (result) return result;
                }
    for (unsigned i = 0; i < 6; ++i)
        REQUIRE(clamp(bounds[i]) == (bounds[i] > 4096 ? 4096 : bounds[i]));
    unsigned count = 0;
    for (unsigned i = 0; i < 7; ++i)
        for (unsigned j = 0; j < 7; ++j)
            for (unsigned wrong = 0; wrong < 2; ++wrong) {
                int check = relay_case(edge[i], edge[j], edge[i]^wrong);
                if (check) return check;
                for (unsigned mode = 0; mode < 2; ++mode) {
                    int result = dispatch_case(edge[i], edge[j], edge[i]^wrong,
                                               mode ? Aid_Kind_Notice : Aid_Kind_Data);
                    if (result) return result;
                    ++count;
                }
            }
    REQUIRE(count == 196);
    for (unsigned wrong = 0; wrong < 2; ++wrong) {
        const uint64_t from[2] = {23, UINT64_MAX};
        uint64_t to[2] = {88,99};
        _Atomic uint32_t head = UINT32_MAX, tail = 8;
        REQUIRE(forward(from, &head, 0, to, &tail, 9, 23+wrong) == wrong);
        REQUIRE(head == (wrong ? UINT32_MAX : 0) && tail == (wrong ? 8u : 9u));
        REQUIRE(to[0] == (wrong ? 88u : 23u) && to[1] == (wrong ? 99u : UINT64_MAX));
    }
    return 0;
}
