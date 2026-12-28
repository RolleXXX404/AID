	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	relay
	.p2align	2
	.type	relay,@function
relay:
	mv	a7, a0
	ld	t0, 0(a0)
	li	a0, 1
	bne	t0, a6, .LBB0_3
	ld	a7, 8(a7)
	addi	a7, a7, 1
	li	a0, 2
	beqz	a7, .LBB0_3
	li	a0, 0
	sd	a6, 0(a3)
	sd	a7, 8(a3)
	fence	rw, w
	sw	a5, 0(a4)
	fence	rw, w
	sw	a2, 0(a1)
.LBB0_3:
	ret
.Lfunc_end0:
	.size	relay, .Lfunc_end0-relay

	.section	".note.GNU-stack","",@progbits
