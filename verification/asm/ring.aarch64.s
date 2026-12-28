	.text
	.file	"aid.ll"
	.globl	post_signal
	.p2align	2
	.type	post_signal,@function
post_signal:
	lsr	x9, x4, #32
	cbnz	x9, .LBB0_2
	mov	x8, x0
	mov	w0, wzr
	mov	w9, #28
	stp	x9, x3, [x8]
	stp	x4, x5, [x8, #16]
	stp	xzr, xzr, [x8, #32]
	stp	xzr, xzr, [x8, #48]
	stlr	w2, [x1]
	ret
.LBB0_2:
	mov	w0, #1
	ret
.Lfunc_end0:
	.size	post_signal, .Lfunc_end0-post_signal

	.globl	ring_bytes
	.p2align	2
	.type	ring_bytes,@function
ring_bytes:
	mov	w8, #64
	add	x9, x0, #511
	sub	x10, x0, #1
	orr	x8, x8, x0, lsl #7
	tst	x9, x0
	csel	x8, xzr, x8, ne
	cmp	x10, #256
	csel	x0, x8, xzr, lo
	ret
.Lfunc_end1:
	.size	ring_bytes, .Lfunc_end1-ring_bytes

	.section	".note.GNU-stack","",@progbits
