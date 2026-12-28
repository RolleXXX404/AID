	.text
	.file	"aid.ll"
	.globl	ipc_extra
	.p2align	2
	.type	ipc_extra,@function
ipc_extra:
	ubfx	x9, x0, #20, #3
	mov	x8, x0
	mov	x0, #-1
	cmp	x9, #4
	b.hi	.LBB0_4
	ubfx	x10, x8, #16, #4
	add	x9, x10, x9
	cmp	x9, #8
	b.hs	.LBB0_4
	ubfx	x9, x8, #23, #8
	tbnz	w8, #31, .LBB0_5
	cmp	x9, #0
	csetm	x0, ne
.LBB0_4:
	ret
.LBB0_5:
	add	x0, x9, #1
	ret
.Lfunc_end0:
	.size	ipc_extra, .Lfunc_end0-ipc_extra

	.section	".note.GNU-stack","",@progbits
