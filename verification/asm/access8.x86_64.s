	.text
	.file	"aid.ll"
	.globl	sq_write_offset__n_8
	.p2align	4, 0x90
	.type	sq_write_offset__n_8,@function
sq_write_offset__n_8:
	movl	(%rdi), %eax
	movl	%esi, %ecx
	subl	%eax, %ecx
	andl	$7, %esi
	shll	$6, %esi
	leal	64(%rsi), %edx
	xorl	%eax, %eax
	cmpl	$8, %ecx
	cmovbl	%edx, %eax
	retq
.Lfunc_end0:
	.size	sq_write_offset__n_8, .Lfunc_end0-sq_write_offset__n_8

	.globl	cq_read_offset__n_8
	.p2align	4, 0x90
	.type	cq_read_offset__n_8,@function
cq_read_offset__n_8:
	movl	(%rdi), %ecx
	xorl	%eax, %eax
	subl	%esi, %ecx
	je	.LBB1_3
	movl	$1, %eax
	cmpl	$16, %ecx
	ja	.LBB1_3
	andl	$15, %esi
	shll	$5, %esi
	addl	$576, %esi
	movl	%esi, %eax
.LBB1_3:
	retq
.Lfunc_end1:
	.size	cq_read_offset__n_8, .Lfunc_end1-cq_read_offset__n_8

	.section	".note.GNU-stack","",@progbits
