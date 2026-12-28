	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	forward
	.p2align	2
	.type	forward,@function
forward:
	ld	t0, 0(a0)
	li	a7, 1
	bne	t0, a6, .LBB0_2
	ld	a0, 8(a0)
	li	a7, 0
	sd	a6, 0(a3)
	sd	a0, 8(a3)
	fence	rw, w
	sw	a5, 0(a4)
	fence	rw, w
	sw	a2, 0(a1)
.LBB0_2:
	mv	a0, a7
	ret
.Lfunc_end0:
	.size	forward, .Lfunc_end0-forward

	.section	".note.GNU-stack","",@progbits
