	.text
	.file	"aid.ll"
	.globl	sq_write_offset
	.p2align	4
	.type	sq_write_offset,@function
sq_write_offset:
	sub	w8, w2, #1
	orr	w9, w2, #0xffffff00
	tst	w8, w9
	b.eq	.LBB0_2
	mov	w0, wzr
	ret
.LBB0_2:
	ldar	w9, [x0]
	and	w8, w8, w1
	lsl	w8, w8, #6
	sub	w9, w1, w9
	cmp	w9, w2
	add	w8, w8, #64
	csel	w0, wzr, w8, hs
	ret
.Lfunc_end0:
	.size	sq_write_offset, .Lfunc_end0-sq_write_offset

	.globl	cq_read_offset
	.p2align	4
	.type	cq_read_offset,@function
cq_read_offset:
	sub	w8, w2, #1
	orr	w9, w2, #0xffffff00
	tst	w8, w9
	b.ne	.LBB1_2
	ldar	w8, [x0]
	subs	w9, w8, w1
	b.ne	.LBB1_3
.LBB1_2:
	mov	w0, wzr
	ret
.LBB1_3:
	lsl	w8, w2, #1
	cmp	w9, w8
	b.ls	.LBB1_5
	mov	w0, #1
	ret
.LBB1_5:
	lsl	w9, w2, #6
	sub	w8, w8, #1
	and	w8, w8, w1
	add	w8, w9, w8, lsl #5
	add	w0, w8, #64
	ret
.Lfunc_end1:
	.size	cq_read_offset, .Lfunc_end1-cq_read_offset

	.section	".note.GNU-stack","",@progbits
