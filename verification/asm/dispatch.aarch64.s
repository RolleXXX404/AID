	.text
	.file	"aid.ll"
	.globl	dispatch
	.p2align	2
	.type	dispatch,@function
dispatch:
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
	cmp	w7, #17
	mov	w9, #16
	str	x8, [x3, #24]
	cinc	w8, w9, eq
	mov	w0, wzr
	str	x6, [x3, #8]
	stp	w8, wzr, [x3]
	csel	w8, w7, wzr, eq
	stp	w8, wzr, [x3, #16]
	stlr	w5, [x4]
	stlr	w2, [x1]
	ret
.Lfunc_end0:
	.size	dispatch, .Lfunc_end0-dispatch

	.section	".note.GNU-stack","",@progbits
