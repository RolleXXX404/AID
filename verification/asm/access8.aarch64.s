	.text
	.file	"aid.ll"
	.globl	sq_write_offset__n_8
	.p2align	2
	.type	sq_write_offset__n_8,@function
sq_write_offset__n_8:
	ldar	w8, [x0]
	ubfiz	w9, w1, #6, #3
	sub	w8, w1, w8
	add	w9, w9, #64
	cmp	w8, #8
	csel	w0, w9, wzr, lo
	ret
.Lfunc_end0:
	.size	sq_write_offset__n_8, .Lfunc_end0-sq_write_offset__n_8

	.globl	cq_read_offset__n_8
	.p2align	2
	.type	cq_read_offset__n_8,@function
cq_read_offset__n_8:
	ldar	w8, [x0]
	subs	w8, w8, w1
	b.ne	.LBB1_2
	mov	w0, wzr
	ret
.LBB1_2:
	ubfiz	w9, w1, #5, #4
	mov	w10, #1
	cmp	w8, #16
	add	w8, w9, #576
	csel	w0, w10, w8, hi
	ret
.Lfunc_end1:
	.size	cq_read_offset__n_8, .Lfunc_end1-cq_read_offset__n_8

	.section	".note.GNU-stack","",@progbits
