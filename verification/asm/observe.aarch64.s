	.text
	.file	"aid.ll"
	.globl	observe_cq
	.p2align	2
	.type	observe_cq,@function
observe_cq:
	ldar	w8, [x0]
	subs	w8, w8, w1
	b.ne	.LBB0_4
	ldar	w8, [x0]
	subs	w8, w8, w1
	b.ne	.LBB0_4
	ldar	w8, [x0]
	subs	w8, w8, w1
	b.ne	.LBB0_4
	ldar	w8, [x0]
	subs	w8, w8, w1
	b.eq	.LBB0_5
.LBB0_4:
	cmp	w8, #17
	mov	w9, #17
	csel	w0, w8, w9, lo
	ret
.LBB0_5:
	mov	w0, wzr
	ret
.Lfunc_end0:
	.size	observe_cq, .Lfunc_end0-observe_cq

	.section	".note.GNU-stack","",@progbits
