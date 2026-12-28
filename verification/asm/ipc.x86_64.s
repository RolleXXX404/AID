	.text
	.file	"aid.ll"
	.globl	ipc_extra
	.p2align	4, 0x90
	.type	ipc_extra,@function
ipc_extra:
	movl	%edi, %ecx
	shrl	$20, %ecx
	andl	$7, %ecx
	movq	$-1, %rax
	cmpl	$4, %ecx
	ja	.LBB0_5
	movl	%edi, %edx
	shrl	$16, %edx
	andl	$15, %edx
	addq	%rdx, %rcx
	cmpl	$8, %ecx
	jae	.LBB0_5
	movl	%edi, %eax
	shrl	$23, %eax
	movzbl	%al, %eax
	testl	%edi, %edi
	js	.LBB0_3
	xorl	%ecx, %ecx
	negq	%rax
	sbbq	%rcx, %rcx
	movq	%rcx, %rax
.LBB0_5:
	retq
.LBB0_3:
	incq	%rax
	retq
.Lfunc_end0:
	.size	ipc_extra, .Lfunc_end0-ipc_extra

	.section	".note.GNU-stack","",@progbits
