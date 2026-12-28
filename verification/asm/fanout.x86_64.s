	.text
	.file	"aid.ll"
	.globl	fanout
	.p2align	4, 0x90
	.type	fanout,@function
fanout:
	pushq	%rbp
	pushq	%r15
	pushq	%r14
	pushq	%rbx
	movq	64(%rsp), %r10
	movq	(%rdi), %r11
	movl	$21, %eax
	cmpq	%r10, %r11
	jne	.LBB0_3
	movl	12(%rdi), %r11d
	movl	$22, %eax
	cmpl	$255, %r11d
	ja	.LBB0_3
	movl	56(%rsp), %eax
	movq	48(%rsp), %rbx
	movq	40(%rsp), %r14
	movl	8(%rdi), %edi
	xorl	%r15d, %r15d
	cmpl	$1, %edi
	sete	%r15b
	leal	2(,%r15,2), %ebp
	movq	%r10, (%rcx)
	movl	%ebp, 8(%rcx)
	movl	%r11d, 12(%rcx)
	movl	%r9d, (%r8)
	movq	%r10, (%r14)
	movl	%ebp, 8(%r14)
	movl	%edi, 12(%r14)
	movl	%eax, (%rbx)
	movl	%edx, (%rsi)
	movl	$20, %eax
.LBB0_3:
	popq	%rbx
	popq	%r14
	popq	%r15
	popq	%rbp
	retq
.Lfunc_end0:
	.size	fanout, .Lfunc_end0-fanout

	.section	".note.GNU-stack","",@progbits
