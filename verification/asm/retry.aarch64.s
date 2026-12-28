	.text
	.file	"aid.ll"
	.globl	try_offer
	.p2align	2
	.type	try_offer,@function
try_offer:
	ldar	w8, [x3]
	cbnz	w8, .LBB0_4
	ldar	w8, [x3]
	cbnz	w8, .LBB0_4
	ldar	w8, [x3]
	cbnz	w8, .LBB0_4
	ldar	w8, [x3]
	cbz	w8, .LBB0_5
.LBB0_4:
	str	w4, [x0]
	mov	w0, wzr
	stlr	w2, [x1]
	ret
.LBB0_5:
	mov	w0, #1
	ret
.Lfunc_end0:
	.size	try_offer, .Lfunc_end0-try_offer

	.globl	attempts
	.p2align	2
	.type	attempts,@function
attempts:
	cmp	w0, #2
	b.lo	.LBB1_3
	b.ne	.LBB1_4
	mov	w0, #2
	ret
.LBB1_3:
	mov	w0, #1
	ret
.LBB1_4:
	cmp	w0, #4
	b.lo	.LBB1_6
	mov	w8, #4
	cinc	w0, w8, ne
	ret
.LBB1_6:
	mov	w0, #3
	ret
.Lfunc_end1:
	.size	attempts, .Lfunc_end1-attempts

	.section	".note.GNU-stack","",@progbits
