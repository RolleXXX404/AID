	.text
	.file	"aid.ll"
	.globl	post_notify
	.p2align	2
	.type	post_notify,@function
post_notify:
	lsr	x8, x4, #32
	cbnz	x8, .LBB0_4
	cbz	w6, .LBB0_5
	cmp	w6, #1
	b.ne	.LBB0_7
	mov	x5, xzr
	mov	w8, #29
	b	.LBB0_6
.LBB0_4:
	mov	w0, #1
	ret
.LBB0_5:
	mov	w8, #28
.LBB0_6:
	stp	x8, x3, [x0]
	stp	x4, x5, [x0, #16]
	stp	xzr, xzr, [x0, #32]
	stp	xzr, xzr, [x0, #48]
	mov	w0, wzr
	stlr	w2, [x1]
	ret
.LBB0_7:
	mov	w0, #2
	ret
.Lfunc_end0:
	.size	post_notify, .Lfunc_end0-post_notify

	.section	".note.GNU-stack","",@progbits
