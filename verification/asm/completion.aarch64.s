	.text
	.file	"aid.ll"
	.globl	accept_cqe
	.p2align	2
	.type	accept_cqe,@function
accept_cqe:
	ldr	x8, [x0]
	cmp	x8, x3
	b.ne	.LBB0_5
	ldr	x8, [x0, #8]
	cmp	x8, x4
	b.ne	.LBB0_6
	ldr	x8, [x0, #16]
	cmp	x8, x5
	b.ne	.LBB0_7
	ldr	x8, [x0, #24]
	cmp	x8, x6
	b.ne	.LBB0_8
	mov	w0, wzr
	stlr	w2, [x1]
	ret
.LBB0_5:
	mov	w0, #1
	ret
.LBB0_6:
	mov	w0, #2
	ret
.LBB0_7:
	mov	w0, #3
	ret
.LBB0_8:
	mov	w0, #4
	ret
.Lfunc_end0:
	.size	accept_cqe, .Lfunc_end0-accept_cqe

	.section	".note.GNU-stack","",@progbits
