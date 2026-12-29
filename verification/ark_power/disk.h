/* Private test interface. No ABI or driver code is linked from AID Core. */
#pragma once
#include <stddef.h>
#include <stdint.h>

enum { READ = 0, WRITE = 1, FLUSH = 4 };
_Noreturn void reply(uint32_t magic, const void *data, uint32_t size);
_Noreturn void fault(uint32_t where);
void open_test_disk(void);
void transfer(unsigned op, uint64_t sector, uint64_t page[64]);
