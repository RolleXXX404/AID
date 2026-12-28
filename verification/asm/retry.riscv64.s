	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	try_offer
	.p2align	2
	.type	try_offer,@function
try_offer:
	lw	a5, 0(a3)
	fence	r, rw
	bnez	a5, .LBB0_4
	lw	a5, 0(a3)
	fence	r, rw
	bnez	a5, .LBB0_4
	lw	a5, 0(a3)
	fence	r, rw
	bnez	a5, .LBB0_4
	lw	a3, 0(a3)
	fence	r, rw
	beqz	a3, .LBB0_5
.LBB0_4:
	sw	a4, 0(a0)
	fence	rw, w
	sw	a2, 0(a1)
	li	a0, 0
	ret
.LBB0_5:
	li	a0, 1
	ret
.Lfunc_end0:
	.size	try_offer, .Lfunc_end0-try_offer

	.globl	attempts
	.p2align	2
	.type	attempts,@function
attempts:
	li	a2, 2
	li	a1, 1
	bltu	a0, a2, .LBB1_4
	li	a1, 2
	beq	a0, a2, .LBB1_4
	li	a1, 3
	bgeu	a1, a0, .LBB1_4
	addi	a0, a0, -4
	seqz	a0, a0
	xori	a1, a0, 5
.LBB1_4:
	mv	a0, a1
	ret
.Lfunc_end1:
	.size	attempts, .Lfunc_end1-attempts

	.section	".note.GNU-stack","",@progbits
