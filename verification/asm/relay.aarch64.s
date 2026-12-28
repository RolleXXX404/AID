	.text
	.file	"aid.ll"
	.globl	relay
	.p2align	2
	.type	relay,@function
relay:
	ldr	x8, [x0]
	cmp	x8, x6
	b.ne	.LBB0_3
	ldr	x8, [x0, #8]
	adds	x8, x8, #1
	b.lo	.LBB0_4
	mov	w0, #2
	ret
.LBB0_3:
	mov	w0, #1
	ret
.LBB0_4:
	mov	w0, wzr
	stp	x6, x8, [x3]
	stlr	w5, [x4]
	stlr	w2, [x1]
	ret
.Lfunc_end0:
	.size	relay, .Lfunc_end0-relay

	.section	".note.GNU-stack","",@progbits
