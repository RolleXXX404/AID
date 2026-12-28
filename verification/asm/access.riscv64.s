	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	sq_write_offset
	.p2align	2
	.type	sq_write_offset,@function
sq_write_offset:
	addiw	a3, a2, -1
	ori	a4, a2, -256
	and	a4, a3, a4
	bnez	a4, .LBB0_3
	lw	a0, 0(a0)
	subw	a0, a1, a0
	fence	r, rw
	bgeu	a0, a2, .LBB0_3
	and	a1, a3, a1
	slli	a1, a1, 6
	addiw	a0, a1, 64
	ret
.LBB0_3:
	li	a0, 0
	ret
.Lfunc_end0:
	.size	sq_write_offset, .Lfunc_end0-sq_write_offset

	.globl	cq_read_offset
	.p2align	2
	.type	cq_read_offset,@function
cq_read_offset:
	addiw	a3, a2, -1
	ori	a4, a2, -256
	and	a3, a3, a4
	bnez	a3, .LBB1_2
	lw	a0, 0(a0)
	fence	r, rw
	bne	a0, a1, .LBB1_4
.LBB1_2:
	li	a0, 0
.LBB1_3:
	ret
.LBB1_4:
	subw	a4, a0, a1
	slliw	a3, a2, 1
	li	a0, 1
	bltu	a3, a4, .LBB1_3
	slli	a2, a2, 6
	addi	a3, a3, -1
	and	a1, a3, a1
	slli	a1, a1, 5
	add	a1, a2, a1
	addiw	a0, a1, 64
	ret
.Lfunc_end1:
	.size	cq_read_offset, .Lfunc_end1-cq_read_offset

	.section	".note.GNU-stack","",@progbits
