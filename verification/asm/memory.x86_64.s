	.text
	.file	"aid.ll"
	.globl	peek
	.p2align	4, 0x90
	.type	peek,@function
peek:
	cmpq	$8, %rsi
	jae	.LBB0_1
	movq	(%rdi,%rsi,8), %rax
	retq
.LBB0_1:
	xorl	%eax, %eax
	retq
.Lfunc_end0:
	.size	peek, .Lfunc_end0-peek

	.globl	distance
	.p2align	4, 0x90
	.type	distance,@function
distance:
	movl	(%rdi), %eax
	subl	%esi, %eax
	retq
.Lfunc_end1:
	.size	distance, .Lfunc_end1-distance

	.globl	byte_count
	.p2align	4, 0x90
	.type	byte_count,@function
byte_count:
	movq	%rdi, %rax
	xorl	%ecx, %ecx
	mulq	%rsi
	cmovoq	%rcx, %rax
	retq
.Lfunc_end2:
	.size	byte_count, .Lfunc_end2-byte_count

	.section	".note.GNU-stack","",@progbits
