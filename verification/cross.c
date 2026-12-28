/* Minimal C support for native.c without a target libc or a dynamic loader.
   The assembly entry calls main with the target's normal C stack alignment.
   Its only Linux syscall is exit(status). */
#include <stddef.h>

#if defined(__x86_64__)
__asm__(".global _start, finish\n"
        "_start: call main\n"
        "mov %eax, %edi\n"
        "finish: mov $60, %eax\n"
        "syscall\n");
#elif defined(__aarch64__)
__asm__(".global _start, finish\n"
        "_start: bl main\n"
        "finish: mov x8, #93\n"
        "svc #0\n");
#elif defined(__riscv) && __riscv_xlen == 64
__asm__(".global _start, finish\n"
        "_start: call main\n"
        "finish: li a7, 93\n"
        "ecall\n");
#else
#error "Unsupported QEMU user-mode target"
#endif

void *memset(void *dst, int value, size_t n) {
    unsigned char *p = dst;
    for (size_t i = 0; i < n; ++i) p[i] = (unsigned char)value;
    return dst;
}

void *memcpy(void *dst, const void *src, size_t n) {
    unsigned char *p = dst;
    const unsigned char *q = src;
    for (size_t i = 0; i < n; ++i) p[i] = q[i];
    return dst;
}

int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *p = a, *q = b;
    for (size_t i = 0; i < n; ++i)
        if (p[i] != q[i]) return (int)p[i] - (int)q[i];
    return 0;
}
