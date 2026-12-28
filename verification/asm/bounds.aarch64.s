	.text
	.file	"aid.ll"
	.globl	clamp
	.p2align	2
	.type	clamp,@function
clamp:
	mov	w8, #4096
	cmp	w0, #1, lsl #12
	csel	w0, w0, w8, lo
	ret
.Lfunc_end0:
	.size	clamp, .Lfunc_end0-clamp

	.section	".note.GNU-stack","",@progbits
