	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	post_notify
	.p2align	2
	.type	post_notify,@function
post_notify:
	srli	t0, a4, 32
	li	a7, 1
	bnez	t0, .LBB0_6
	beqz	a6, .LBB0_4
	li	a5, 1
	li	a7, 2
	bne	a6, a5, .LBB0_6
	li	a5, 0
	li	a6, 29
	j	.LBB0_5
.LBB0_4:
	li	a6, 28
.LBB0_5:
	li	a7, 0
	sd	a6, 0(a0)
	sd	a3, 8(a0)
	sd	a4, 16(a0)
	sd	a5, 24(a0)
	sd	zero, 32(a0)
	sd	zero, 40(a0)
	sd	zero, 48(a0)
	sd	zero, 56(a0)
	fence	rw, w
	sw	a2, 0(a1)
.LBB0_6:
	mv	a0, a7
	ret
.Lfunc_end0:
	.size	post_notify, .Lfunc_end0-post_notify

	.section	".note.GNU-stack","",@progbits
