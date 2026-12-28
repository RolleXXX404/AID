	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	accept_cqe
	.p2align	2
	.type	accept_cqe,@function
accept_cqe:
	ld	t0, 0(a0)
	li	a7, 1
	bne	t0, a3, .LBB0_5
	ld	a3, 8(a0)
	li	a7, 2
	bne	a3, a4, .LBB0_5
	ld	a3, 16(a0)
	li	a7, 3
	bne	a3, a5, .LBB0_5
	ld	a0, 24(a0)
	li	a7, 4
	bne	a0, a6, .LBB0_5
	li	a7, 0
	fence	rw, w
	sw	a2, 0(a1)
.LBB0_5:
	mv	a0, a7
	ret
.Lfunc_end0:
	.size	accept_cqe, .Lfunc_end0-accept_cqe

	.section	".note.GNU-stack","",@progbits
