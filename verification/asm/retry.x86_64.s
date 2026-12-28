	.text
	.file	"aid.ll"
	.globl	try_offer
	.p2align	4, 0x90
	.type	try_offer,@function
try_offer:
	movl	(%rcx), %eax
	testl	%eax, %eax
	jne	.LBB0_6
	movl	(%rcx), %eax
	testl	%eax, %eax
	jne	.LBB0_6
	movl	(%rcx), %eax
	testl	%eax, %eax
	jne	.LBB0_6
	movl	(%rcx), %eax
	testl	%eax, %eax
	je	.LBB0_4
.LBB0_6:
	movl	%r8d, (%rdi)
	movl	%edx, (%rsi)
	xorl	%eax, %eax
	retq
.LBB0_4:
	movl	$1, %eax
	retq
.Lfunc_end0:
	.size	try_offer, .Lfunc_end0-try_offer

	.globl	attempts
	.p2align	4, 0x90
	.type	attempts,@function
attempts:
	movl	$1, %eax
	cmpl	$2, %edi
	jb	.LBB1_4
	movl	$2, %eax
	je	.LBB1_4
	movl	$3, %eax
	cmpl	$4, %edi
	jb	.LBB1_4
	sete	%al
	movzbl	%al, %eax
	xorl	$5, %eax
.LBB1_4:
	retq
.Lfunc_end1:
	.size	attempts, .Lfunc_end1-attempts

	.section	".note.GNU-stack","",@progbits
