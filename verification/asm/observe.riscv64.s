	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	observe_cq
	.p2align	2
	.type	observe_cq,@function
observe_cq:
	mv	a2, a0
	lw	a0, 0(a0)
	subw	a0, a0, a1
	fence	r, rw
	bnez	a0, .LBB0_4
	lw	a0, 0(a2)
	subw	a0, a0, a1
	fence	r, rw
	bnez	a0, .LBB0_4
	lw	a0, 0(a2)
	subw	a0, a0, a1
	fence	r, rw
	bnez	a0, .LBB0_4
	lw	a0, 0(a2)
	subw	a0, a0, a1
	fence	r, rw
	beqz	a0, .LBB0_6
.LBB0_4:
	li	a1, 17
	bltu	a0, a1, .LBB0_6
	li	a0, 17
.LBB0_6:
	ret
.Lfunc_end0:
	.size	observe_cq, .Lfunc_end0-observe_cq

	.section	".note.GNU-stack","",@progbits
