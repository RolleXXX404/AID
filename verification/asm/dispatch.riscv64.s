	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	dispatch
	.p2align	2
	.type	dispatch,@function
dispatch:
	mv	t0, a0
	ld	t1, 0(a0)
	li	a0, 1
	bne	t1, a6, .LBB0_3
	ld	t0, 8(t0)
	addi	t0, t0, 1
	li	a0, 2
	beqz	t0, .LBB0_3
	li	a0, 0
	addi	a7, a7, -17
	seqz	a7, a7
	addi	t1, a7, 16
	sw	t1, 0(a3)
	negw	a7, a7
	andi	a7, a7, 17
	sd	a6, 8(a3)
	sw	a7, 16(a3)
	sd	t0, 24(a3)
	sw	zero, 4(a3)
	sw	zero, 20(a3)
	fence	rw, w
	sw	a5, 0(a4)
	fence	rw, w
	sw	a2, 0(a1)
.LBB0_3:
	ret
.Lfunc_end0:
	.size	dispatch, .Lfunc_end0-dispatch

	.section	".note.GNU-stack","",@progbits
