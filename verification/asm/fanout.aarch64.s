	.text
	.file	"aid.ll"
	.globl	fanout
	.p2align	2
	.type	fanout,@function
fanout:
	ldr	x8, [sp, #8]
	ldr	x9, [x0]
	cmp	x9, x8
	b.ne	.LBB0_3
	ldr	w9, [x0, #12]
	cmp	w9, #255
	b.hi	.LBB0_4
	ldr	w10, [x0, #8]
	mov	w11, #2
	mov	w12, #4
	str	x8, [x3]
	mov	w0, #20
	cmp	w10, #1
	csel	w11, w12, w11, eq
	stp	w11, w9, [x3, #8]
	stlr	w5, [x4]
	str	x8, [x6]
	ldr	w8, [sp]
	stp	w11, w10, [x6, #8]
	stlr	w8, [x7]
	stlr	w2, [x1]
	ret
.LBB0_3:
	mov	w0, #21
	ret
.LBB0_4:
	mov	w0, #22
	ret
.Lfunc_end0:
	.size	fanout, .Lfunc_end0-fanout

	.section	".note.GNU-stack","",@progbits
