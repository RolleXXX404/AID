	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	sq_space
	.p2align	2
	.type	sq_space,@function
sq_space:
	addiw	a3, a2, -1
	li	a4, 256
	bgeu	a3, a4, .LBB0_2
	addiw	a3, a2, 511
	and	a3, a3, a2
	beqz	a3, .LBB0_3
.LBB0_2:
	li	a0, 0
	ret
.LBB0_3:
	lw	a0, 0(a0)
	fence	r, rw
	subw	a1, a2, a1
	addw	a0, a1, a0
	sltu	a1, a2, a0
	addiw	a1, a1, -1
	and	a0, a1, a0
	ret
.Lfunc_end0:
	.size	sq_space, .Lfunc_end0-sq_space

	.globl	cq_space
	.p2align	2
	.type	cq_space,@function
cq_space:
	addiw	a3, a2, -1
	li	a4, 256
	bgeu	a3, a4, .LBB1_2
	addiw	a3, a2, 511
	and	a3, a3, a2
	beqz	a3, .LBB1_3
.LBB1_2:
	li	a0, 0
	ret
.LBB1_3:
	lw	a0, 0(a0)
	fence	r, rw
	slliw	a2, a2, 1
	subw	a1, a2, a1
	addw	a0, a1, a0
	sltu	a1, a2, a0
	addiw	a1, a1, -1
	and	a0, a1, a0
	ret
.Lfunc_end1:
	.size	cq_space, .Lfunc_end1-cq_space

	.globl	sq_offset
	.p2align	2
	.type	sq_offset,@function
sq_offset:
	addiw	a2, a1, -1
	sltiu	a3, a2, 256
	and	a1, a1, a2
	seqz	a1, a1
	and	a1, a3, a1
	and	a0, a2, a0
	slli	a0, a0, 6
	addiw	a0, a0, 64
	neg	a1, a1
	and	a0, a1, a0
	ret
.Lfunc_end2:
	.size	sq_offset, .Lfunc_end2-sq_offset

	.globl	cq_offset
	.p2align	2
	.type	cq_offset,@function
cq_offset:
	addiw	a2, a1, -1
	li	a3, 256
	bgeu	a2, a3, .LBB3_2
	addiw	a2, a1, 511
	and	a2, a2, a1
	beqz	a2, .LBB3_3
.LBB3_2:
	li	a0, 0
	ret
.LBB3_3:
	slli	a2, a1, 6
	slli	a1, a1, 1
	addi	a1, a1, -1
	and	a0, a1, a0
	slli	a0, a0, 5
	add	a0, a2, a0
	addiw	a0, a0, 64
	ret
.Lfunc_end3:
	.size	cq_offset, .Lfunc_end3-cq_offset

	.globl	need_wakeup
	.p2align	2
	.type	need_wakeup,@function
need_wakeup:
	lw	a0, 0(a0)
	andi	a0, a0, 1
	fence	r, rw
	ret
.Lfunc_end4:
	.size	need_wakeup, .Lfunc_end4-need_wakeup

	.globl	post_completion
	.p2align	2
	.type	post_completion,@function
post_completion:
	ld	a4, 0(a3)
	ld	a5, 8(a3)
	ld	a6, 16(a3)
	ld	a3, 24(a3)
	sd	a4, 0(a0)
	sd	a5, 8(a0)
	sd	a6, 16(a0)
	sd	a3, 24(a0)
	fence	rw, w
	sw	a2, 0(a1)
	li	a0, 0
	ret
.Lfunc_end5:
	.size	post_completion, .Lfunc_end5-post_completion

	.section	".note.GNU-stack","",@progbits
