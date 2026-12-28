	.text
	.file	"aid.ll"
	.globl	peek
	.p2align	2
	.type	peek,@function
peek:
	cmp	x1, #8
	b.hs	.LBB0_2
	ldr	x0, [x0, x1, lsl #3]
	ret
.LBB0_2:
	mov	x0, xzr
	ret
.Lfunc_end0:
	.size	peek, .Lfunc_end0-peek

	.globl	distance
	.p2align	2
	.type	distance,@function
distance:
	ldar	w8, [x0]
	sub	w0, w8, w1
	ret
.Lfunc_end1:
	.size	distance, .Lfunc_end1-distance

	.globl	byte_count
	.p2align	2
	.type	byte_count,@function
byte_count:
	umulh	x8, x0, x1
	mul	x9, x0, x1
	cmp	xzr, x8
	csel	x0, xzr, x9, ne
	ret
.Lfunc_end2:
	.size	byte_count, .Lfunc_end2-byte_count

	.section	".note.GNU-stack","",@progbits
