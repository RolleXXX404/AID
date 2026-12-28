	.text
	.file	"aid.ll"
	.globl	sq_space
	.p2align	2
	.type	sq_space,@function
sq_space:
	sub	w8, w2, #1
	cmp	w8, #256
	b.hs	.LBB0_2
	add	w8, w2, #511
	tst	w8, w2
	b.eq	.LBB0_3
.LBB0_2:
	mov	w0, wzr
	ret
.LBB0_3:
	ldar	w8, [x0]
	sub	w8, w1, w8
	subs	w8, w2, w8
	csel	w0, wzr, w8, lo
	ret
.Lfunc_end0:
	.size	sq_space, .Lfunc_end0-sq_space

	.globl	cq_space
	.p2align	2
	.type	cq_space,@function
cq_space:
	sub	w8, w2, #1
	cmp	w8, #256
	b.hs	.LBB1_2
	add	w8, w2, #511
	tst	w8, w2
	b.eq	.LBB1_3
.LBB1_2:
	mov	w0, wzr
	ret
.LBB1_3:
	ldar	w8, [x0]
	lsl	w9, w2, #1
	sub	w8, w1, w8
	subs	w8, w9, w8
	csel	w0, wzr, w8, lo
	ret
.Lfunc_end1:
	.size	cq_space, .Lfunc_end1-cq_space

	.globl	sq_offset
	.p2align	2
	.type	sq_offset,@function
sq_offset:
	sub	w9, w1, #1
	mov	w8, #256
	and	w10, w9, w0
	tst	w1, w9
	lsl	w10, w10, #6
	ccmp	w9, w8, #2, eq
	add	w8, w10, #64
	csel	w0, w8, wzr, lo
	ret
.Lfunc_end2:
	.size	sq_offset, .Lfunc_end2-sq_offset

	.globl	cq_offset
	.p2align	2
	.type	cq_offset,@function
cq_offset:
	sub	w8, w1, #1
	cmp	w8, #256
	b.hs	.LBB3_2
	add	w8, w1, #511
	tst	w8, w1
	b.eq	.LBB3_3
.LBB3_2:
	mov	w0, wzr
	ret
.LBB3_3:
	lsl	w8, w1, #1
	lsl	w9, w1, #6
	sub	w8, w8, #1
	and	w8, w8, w0
	add	w8, w9, w8, lsl #5
	add	w0, w8, #64
	ret
.Lfunc_end3:
	.size	cq_offset, .Lfunc_end3-cq_offset

	.globl	need_wakeup
	.p2align	2
	.type	need_wakeup,@function
need_wakeup:
	ldar	w8, [x0]
	and	w0, w8, #0x1
	ret
.Lfunc_end4:
	.size	need_wakeup, .Lfunc_end4-need_wakeup

	.globl	post_completion
	.p2align	2
	.type	post_completion,@function
post_completion:
	ldp	x8, x9, [x3]
	ldp	x10, x11, [x3, #16]
	stp	x8, x9, [x0]
	stp	x10, x11, [x0, #16]
	mov	w0, wzr
	stlr	w2, [x1]
	ret
.Lfunc_end5:
	.size	post_completion, .Lfunc_end5-post_completion

	.section	".note.GNU-stack","",@progbits
