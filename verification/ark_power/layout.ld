ENTRY(_start)
SECTIONS {
    . = 0x40200000;
    .text : { KEEP(*(.text.start)) *(.text .text.*) }
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data .data.*) }
    .bss (NOLOAD) : ALIGN(4096) {
        __zero_begin = .;
        *(.bss .bss.* COMMON)
        . = ALIGN(16);
        __zero_end = .;
        . += 0x10000;
        __stack_top = .;
    }
    ASSERT(. < 0x44000000, "boot input overlaps image")
}
