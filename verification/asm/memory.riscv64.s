	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	peek
	.p2align	2
	.type	peek,@function
peek:
	li	a2, 8
	bgeu	a1, a2, .LBB0_2
	slli	a1, a1, 3
	add	a0, a0, a1
	ld	a0, 0(a0)
	ret
.LBB0_2:
	li	a0, 0
	ret
.Lfunc_end0:
	.size	peek, .Lfunc_end0-peek

	.globl	distance
	.p2align	2
	.type	distance,@function
distance:
	lw	a0, 0(a0)
	subw	a0, a0, a1
	fence	r, rw
	ret
.Lfunc_end1:
	.size	distance, .Lfunc_end1-distance

	.globl	byte_count
	.p2align	2
	.type	byte_count,@function
byte_count:
	mul	a2, a0, a1
	mulhu	a0, a0, a1
	snez	a0, a0
	addi	a0, a0, -1
	and	a0, a0, a2
	ret
.Lfunc_end2:
	.size	byte_count, .Lfunc_end2-byte_count

	.section	".note.GNU-stack","",@progbits
