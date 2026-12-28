	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	post_signal
	.p2align	2
	.type	post_signal,@function
post_signal:
	srli	a7, a4, 32
	li	a6, 1
	bnez	a7, .LBB0_2
	li	a6, 0
	li	a7, 28
	sd	a7, 0(a0)
	sd	a3, 8(a0)
	sd	a4, 16(a0)
	sd	a5, 24(a0)
	sd	zero, 32(a0)
	sd	zero, 40(a0)
	sd	zero, 48(a0)
	sd	zero, 56(a0)
	fence	rw, w
	sw	a2, 0(a1)
.LBB0_2:
	mv	a0, a6
	ret
.Lfunc_end0:
	.size	post_signal, .Lfunc_end0-post_signal

	.globl	ring_bytes
	.p2align	2
	.type	ring_bytes,@function
ring_bytes:
	addi	a1, a0, -1
	ori	a2, a0, -256
	and	a1, a1, a2
	snez	a1, a1
	slli	a0, a0, 7
	addi	a0, a0, 64
	addi	a1, a1, -1
	and	a0, a1, a0
	ret
.Lfunc_end1:
	.size	ring_bytes, .Lfunc_end1-ring_bytes

	.section	".note.GNU-stack","",@progbits
