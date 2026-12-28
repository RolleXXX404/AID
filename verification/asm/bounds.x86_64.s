	.text
	.file	"aid.ll"
	.globl	clamp
	.p2align	4, 0x90
	.type	clamp,@function
clamp:
	cmpl	$4096, %edi
	movl	$4096, %eax
	cmovbl	%edi, %eax
	retq
.Lfunc_end0:
	.size	clamp, .Lfunc_end0-clamp

	.section	".note.GNU-stack","",@progbits
