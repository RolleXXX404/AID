	.text
	.file	"aid.ll"
	.globl	forward
	.p2align	4, 0x90
	.type	forward,@function
forward:
	movq	8(%rsp), %r10
	movq	(%rdi), %r11
	movl	$1, %eax
	cmpq	%r10, %r11
	jne	.LBB0_2
	movq	8(%rdi), %rax
	movq	%r10, (%rcx)
	movq	%rax, 8(%rcx)
	movl	%r9d, (%r8)
	movl	%edx, (%rsi)
	xorl	%eax, %eax
.LBB0_2:
	retq
.Lfunc_end0:
	.size	forward, .Lfunc_end0-forward

	.section	".note.GNU-stack","",@progbits
