	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p1_m2p0_a2p1_zmmul1p0"
	.file	"aid.ll"
	.globl	clamp
	.p2align	2
	.type	clamp,@function
clamp:
	lui	a1, 1
	bltu	a0, a1, .LBB0_2
	lui	a0, 1
.LBB0_2:
	ret
.Lfunc_end0:
	.size	clamp, .Lfunc_end0-clamp

	.section	".note.GNU-stack","",@progbits
