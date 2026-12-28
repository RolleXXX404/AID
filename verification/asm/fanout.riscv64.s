	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	fanout
	.p2align	2
	.type	fanout,@function
fanout:
	ld	t1, 8(sp)
	ld	t2, 0(a0)
	li	t0, 21
	bne	t2, t1, .LBB0_5
	lw	t2, 12(a0)
	li	t3, 255
	li	t0, 22
	bltu	t3, t2, .LBB0_5
	lw	t0, 8(a0)
	ld	a0, 0(sp)
	li	t4, 1
	li	t3, 4
	beq	t0, t4, .LBB0_4
	li	t3, 2
.LBB0_4:
	sd	t1, 0(a3)
	sw	t3, 8(a3)
	sw	t2, 12(a3)
	fence	rw, w
	sw	a5, 0(a4)
	sd	t1, 0(a6)
	sw	t3, 8(a6)
	sw	t0, 12(a6)
	fence	rw, w
	sw	a0, 0(a7)
	fence	rw, w
	sw	a2, 0(a1)
	li	t0, 20
.LBB0_5:
	mv	a0, t0
	ret
.Lfunc_end0:
	.size	fanout, .Lfunc_end0-fanout

	.section	".note.GNU-stack","",@progbits
