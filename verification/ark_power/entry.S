/* One core, physical addressing, interrupts masked throughout the test. */
.section .text.start,"ax",%progbits
.global _start
.type _start,%function
_start:
    msr daifset, #0xf
    ldr x0, =__stack_top
    mov sp, x0
    ldr x0, =__zero_begin
    ldr x1, =__zero_end
1:
    cmp x0, x1
    b.hs 2f
    stp xzr, xzr, [x0], #16
    b 1b
2:
    bl snapshot
3:
    wfe
    b 3b
.size _start,.-_start
.section .note.GNU-stack,"",%progbits
