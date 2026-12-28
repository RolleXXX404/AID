	.text
	.file	"aid.ll"
	.globl	dispatch
	.p2align	4, 0x90
	.type	dispatch,@function
dispatch:
	pushq	%rbx
	movq	16(%rsp), %r10
	movq	(%rdi), %r11
	movl	$1, %eax
	cmpq	%r10, %r11
	jne	.LBB0_3
	movq	8(%rdi), %rdi
	movl	$2, %eax
	incq	%rdi
	je	.LBB0_3
	movl	24(%rsp), %r11d
	xorl	%eax, %eax
	xorl	%ebx, %ebx
	cmpl	$17, %r11d
	sete	%bl
	cmovnel	%eax, %r11d
	orl	$16, %ebx
	movl	%ebx, (%rcx)
	movq	%r10, 8(%rcx)
	movl	%r11d, 16(%rcx)
	movq	%rdi, 24(%rcx)
	movl	$0, 4(%rcx)
	movl	$0, 20(%rcx)
	movl	%r9d, (%r8)
	movl	%edx, (%rsi)
.LBB0_3:
	popq	%rbx
	retq
.Lfunc_end0:
	.size	dispatch, .Lfunc_end0-dispatch

	.section	".note.GNU-stack","",@progbits
