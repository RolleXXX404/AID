	.text
	.file	"aid.ll"
	.globl	sq_space
	.p2align	4, 0x90
	.type	sq_space,@function
sq_space:
	leal	-1(%rdx), %eax
	movl	%edx, %ecx
	orl	$-256, %ecx
	testl	%ecx, %eax
	je	.LBB0_2
	xorl	%eax, %eax
	retq
.LBB0_2:
	movl	(%rdi), %eax
	subl	%eax, %esi
	xorl	%eax, %eax
	subl	%esi, %edx
	cmovbl	%eax, %edx
	movl	%edx, %eax
	retq
.Lfunc_end0:
	.size	sq_space, .Lfunc_end0-sq_space

	.globl	cq_space
	.p2align	4, 0x90
	.type	cq_space,@function
cq_space:
	leal	-1(%rdx), %eax
	movl	%edx, %ecx
	orl	$-256, %ecx
	testl	%ecx, %eax
	je	.LBB1_2
	xorl	%eax, %eax
	retq
.LBB1_2:
	movl	(%rdi), %eax
	subl	%eax, %esi
	addl	%edx, %edx
	xorl	%eax, %eax
	subl	%esi, %edx
	cmovbl	%eax, %edx
	movl	%edx, %eax
	retq
.Lfunc_end1:
	.size	cq_space, .Lfunc_end1-cq_space

	.globl	sq_offset
	.p2align	4, 0x90
	.type	sq_offset,@function
sq_offset:
	leal	-1(%rsi), %ecx
	orl	$-256, %esi
	andl	%ecx, %edi
	shll	$6, %edi
	leal	64(%rdi), %edx
	xorl	%eax, %eax
	testl	%esi, %ecx
	cmovel	%edx, %eax
	retq
.Lfunc_end2:
	.size	sq_offset, .Lfunc_end2-sq_offset

	.globl	cq_offset
	.p2align	4, 0x90
	.type	cq_offset,@function
cq_offset:
	leal	-1(%rsi), %ecx
	movl	%esi, %edx
	orl	$-256, %edx
	xorl	%eax, %eax
	testl	%edx, %ecx
	je	.LBB3_1
	retq
.LBB3_1:
	movl	%esi, %eax
	shll	$6, %eax
	leal	-1(,%rsi,2), %ecx
	andl	%edi, %ecx
	shll	$5, %ecx
	addl	%ecx, %eax
	addl	$64, %eax
	retq
.Lfunc_end3:
	.size	cq_offset, .Lfunc_end3-cq_offset

	.globl	need_wakeup
	.p2align	4, 0x90
	.type	need_wakeup,@function
need_wakeup:
	movl	(%rdi), %eax
	andl	$1, %eax
	retq
.Lfunc_end4:
	.size	need_wakeup, .Lfunc_end4-need_wakeup

	.globl	post_completion
	.p2align	4, 0x90
	.type	post_completion,@function
post_completion:
	movups	(%rcx), %xmm0
	movups	16(%rcx), %xmm1
	movups	%xmm0, (%rdi)
	movups	%xmm1, 16(%rdi)
	movl	%edx, (%rsi)
	xorl	%eax, %eax
	retq
.Lfunc_end5:
	.size	post_completion, .Lfunc_end5-post_completion

	.section	".note.GNU-stack","",@progbits
