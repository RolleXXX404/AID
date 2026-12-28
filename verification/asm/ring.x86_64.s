	.text
	.file	"aid.ll"
	.globl	post_signal
	.p2align	4, 0x90
	.type	post_signal,@function
post_signal:
	movq	%r8, %rax
	shrq	$32, %rax
	movl	$1, %eax
	jne	.LBB0_2
	movq	$28, (%rdi)
	movq	%rcx, 8(%rdi)
	movq	%r8, 16(%rdi)
	movq	%r9, 24(%rdi)
	xorps	%xmm0, %xmm0
	movups	%xmm0, 32(%rdi)
	movups	%xmm0, 48(%rdi)
	movl	%edx, (%rsi)
	xorl	%eax, %eax
.LBB0_2:
	retq
.Lfunc_end0:
	.size	post_signal, .Lfunc_end0-post_signal

	.globl	ring_bytes
	.p2align	4, 0x90
	.type	ring_bytes,@function
ring_bytes:
	leaq	-1(%rdi), %rcx
	movq	%rdi, %rdx
	orq	$-256, %rdx
	shlq	$7, %rdi
	leaq	64(%rdi), %rsi
	xorl	%eax, %eax
	testq	%rdx, %rcx
	cmoveq	%rsi, %rax
	retq
.Lfunc_end1:
	.size	ring_bytes, .Lfunc_end1-ring_bytes

	.section	".note.GNU-stack","",@progbits
