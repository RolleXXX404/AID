	.text
	.file	"aid.ll"
	.globl	post_notify
	.p2align	4, 0x90
	.type	post_notify,@function
post_notify:
	movq	%r8, %rax
	shrq	$32, %rax
	movl	$1, %eax
	jne	.LBB0_6
	movl	8(%rsp), %r10d
	testl	%r10d, %r10d
	je	.LBB0_2
	movl	$2, %eax
	cmpl	$1, %r10d
	jne	.LBB0_6
	movl	$29, %eax
	xorl	%r9d, %r9d
	jmp	.LBB0_5
.LBB0_2:
	movl	$28, %eax
.LBB0_5:
	movq	%rax, (%rdi)
	movq	%rcx, 8(%rdi)
	movq	%r8, 16(%rdi)
	movq	%r9, 24(%rdi)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 32(%rdi)
	movups	%xmm0, 48(%rdi)
	movl	%edx, (%rsi)
	xorl	%eax, %eax
.LBB0_6:
	retq
.Lfunc_end0:
	.size	post_notify, .Lfunc_end0-post_notify

	.section	".note.GNU-stack","",@progbits
