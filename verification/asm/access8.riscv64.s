	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	sq_write_offset__n_8
	.p2align	2
	.type	sq_write_offset__n_8,@function
sq_write_offset__n_8:
	lw	a0, 0(a0)
	subw	a0, a1, a0
	sltiu	a0, a0, 8
	slli	a1, a1, 61
	srli	a1, a1, 55
	addi	a1, a1, 64
	neg	a0, a0
	and	a0, a0, a1
	fence	r, rw
	ret
.Lfunc_end0:
	.size	sq_write_offset__n_8, .Lfunc_end0-sq_write_offset__n_8

	.globl	cq_read_offset__n_8
	.p2align	2
	.type	cq_read_offset__n_8,@function
cq_read_offset__n_8:
	lw	a0, 0(a0)
	fence	r, rw
	bne	a0, a1, .LBB1_3
	li	a0, 0
.LBB1_2:
	ret
.LBB1_3:
	subw	a2, a0, a1
	li	a3, 16
	li	a0, 1
	bltu	a3, a2, .LBB1_2
	slli	a1, a1, 60
	srli	a1, a1, 55
	addi	a0, a1, 576
	ret
.Lfunc_end1:
	.size	cq_read_offset__n_8, .Lfunc_end1-cq_read_offset__n_8

	.section	".note.GNU-stack","",@progbits
