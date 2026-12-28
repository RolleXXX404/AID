	.text
	.file	"aid.ll"
	.globl	sq_write_offset
	.p2align	4, 0x90
	.type	sq_write_offset,@function
sq_write_offset:
	leal	-1(%rdx), %ecx
	movl	%edx, %r8d
	orl	$-256, %r8d
	xorl	%eax, %eax
	testl	%r8d, %ecx
	je	.LBB0_1
.LBB0_3:
	retq
.LBB0_1:
	movl	(%rdi), %edi
	movl	%esi, %r8d
	subl	%edi, %r8d
	cmpl	%edx, %r8d
	jae	.LBB0_3
	andl	%esi, %ecx
	shll	$6, %ecx
	addl	$64, %ecx
	movl	%ecx, %eax
	retq
.Lfunc_end0:
	.size	sq_write_offset, .Lfunc_end0-sq_write_offset

	.globl	cq_read_offset
	.p2align	4, 0x90
	.type	cq_read_offset,@function
cq_read_offset:
	leal	-1(%rdx), %ecx
	movl	%edx, %r8d
	orl	$-256, %r8d
	xorl	%eax, %eax
	testl	%r8d, %ecx
	je	.LBB1_1
.LBB1_4:
	retq
.LBB1_1:
	movl	(%rdi), %edi
	subl	%esi, %edi
	je	.LBB1_4
	leal	(%rdx,%rdx), %ecx
	movl	$1, %eax
	cmpl	%ecx, %edi
	ja	.LBB1_4
	shll	$6, %edx
	decl	%ecx
	andl	%esi, %ecx
	shll	$5, %ecx
	leal	(%rdx,%rcx), %eax
	addl	$64, %eax
	retq
.Lfunc_end1:
	.size	cq_read_offset, .Lfunc_end1-cq_read_offset

	.section	".note.GNU-stack","",@progbits
