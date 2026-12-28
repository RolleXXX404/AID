	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	ipc_extra
	.p2align	2
	.type	ipc_extra,@function
ipc_extra:
	mv	a1, a0
	slli	a2, a0, 41
	srli	a2, a2, 61
	li	a3, 4
	li	a0, -1
	bltu	a3, a2, .LBB0_4
	slli	a3, a1, 44
	srli	a3, a3, 60
	add	a2, a3, a2
	li	a3, 8
	bgeu	a2, a3, .LBB0_4
	slli	a0, a1, 33
	slli	a1, a1, 32
	srli	a0, a0, 56
	bltz	a1, .LBB0_5
	seqz	a0, a0
	addi	a0, a0, -1
.LBB0_4:
	ret
.LBB0_5:
	addi	a0, a0, 1
	ret
.Lfunc_end0:
	.size	ipc_extra, .Lfunc_end0-ipc_extra

	.section	".note.GNU-stack","",@progbits
