	.text
	.file	"aid.ll"
	.globl	forward
	.p2align	2
	.type	forward,@function
forward:
	ldr	x9, [x0]
	cmp	x9, x6
	b.ne	.LBB0_2
	mov	x8, x0
	mov	w0, wzr
	ldr	x8, [x8, #8]
	stp	x6, x8, [x3]
	stlr	w5, [x4]
	stlr	w2, [x1]
	ret
.LBB0_2:
	mov	w0, #1
	ret
.Lfunc_end0:
	.size	forward, .Lfunc_end0-forward

	.section	".note.GNU-stack","",@progbits
