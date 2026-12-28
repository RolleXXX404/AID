	.text
	.file	"aid.ll"
	.globl	relay
	.p2align	4, 0x90
	.type	relay,@function
relay:
	movq	8(%rsp), %r10
	movq	(%rdi), %r11
	movl	$1, %eax
	cmpq	%r10, %r11
	jne	.LBB0_3
	movq	8(%rdi), %rdi
	movl	$2, %eax
	incq	%rdi
	je	.LBB0_3
	movq	%r10, (%rcx)
	movq	%rdi, 8(%rcx)
	movl	%r9d, (%r8)
	movl	%edx, (%rsi)
	xorl	%eax, %eax
.LBB0_3:
	retq
.Lfunc_end0:
	.size	relay, .Lfunc_end0-relay

	.section	".note.GNU-stack","",@progbits
