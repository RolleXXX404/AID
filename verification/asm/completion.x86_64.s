	.text
	.file	"aid.ll"
	.globl	accept_cqe
	.p2align	4, 0x90
	.type	accept_cqe,@function
accept_cqe:
	movq	(%rdi), %r10
	movl	$1, %eax
	cmpq	%rcx, %r10
	jne	.LBB0_5
	movq	8(%rdi), %rcx
	movl	$2, %eax
	cmpq	%r8, %rcx
	jne	.LBB0_5
	movq	16(%rdi), %rcx
	movl	$3, %eax
	cmpq	%r9, %rcx
	jne	.LBB0_5
	movq	24(%rdi), %rcx
	movl	$4, %eax
	cmpq	8(%rsp), %rcx
	jne	.LBB0_5
	movl	%edx, (%rsi)
	xorl	%eax, %eax
.LBB0_5:
	retq
.Lfunc_end0:
	.size	accept_cqe, .Lfunc_end0-accept_cqe

	.section	".note.GNU-stack","",@progbits
