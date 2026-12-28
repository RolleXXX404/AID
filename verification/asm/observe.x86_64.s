	.text
	.file	"aid.ll"
	.globl	observe_cq
	.p2align	4, 0x90
	.type	observe_cq,@function
observe_cq:
	movl	(%rdi), %ecx
	subl	%esi, %ecx
	jne	.LBB0_5
	movl	(%rdi), %ecx
	subl	%esi, %ecx
	jne	.LBB0_5
	movl	(%rdi), %ecx
	subl	%esi, %ecx
	jne	.LBB0_5
	movl	(%rdi), %ecx
	subl	%esi, %ecx
	je	.LBB0_4
.LBB0_5:
	cmpl	$17, %ecx
	movl	$17, %eax
	cmovbl	%ecx, %eax
	retq
.LBB0_4:
	xorl	%eax, %eax
	retq
.Lfunc_end0:
	.size	observe_cq, .Lfunc_end0-observe_cq

	.section	".note.GNU-stack","",@progbits
