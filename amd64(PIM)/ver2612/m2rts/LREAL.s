/* LREAL.s - LTRUNC, LFLOAT, ATOF for AMD64 / x86-64 */

	.globl	LTRUNC
	.globl	LFLOAT
	.globl	ATOF
	.globl	strtod

	.text
	.balign	8

/* PROCEDURE LTRUNC(x: LONGREAL): LONGINT; */
/* Internal M2 procedure: x (8-byte double) at 8(%rsp), result in %eax */
LTRUNC:
	cvttsd2si	8(%rsp), %eax
	ret

	.balign	8
/* PROCEDURE LFLOAT(x: LONGINT): LONGREAL; */
/* Internal M2 procedure: x (32-bit int) at 8(%rsp), result in %xmm0 / %st(0) */
LFLOAT:
	subq	$8, %rsp
	fildl	16(%rsp)
	fstpl	(%rsp)
	movsd	(%rsp), %xmm0
	addq	$8, %rsp
	ret

	.balign	8
/* PROCEDURE ATOF(s: ADDRESS; good: ADDRESS): LONGREAL; */
/* FOREIGN procedure (System V ABI: rdi = s, rsi = good), result in %xmm0 */
ATOF:
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%rsi			/* save good pointer */
	subq	$8, %rsp		/* local endp + 16-byte stack alignment */
	movq	%rsp, %rsi		/* rsi := ADR(endp) */
	call	strtod			/* xmm0 := strtod(s, &endp) */
	movq	(%rsp), %rax		/* rax := endp */
	movq	8(%rsp), %rdx		/* rdx := good */
	cmpq	%rdi, %rax		/* endp != s ? */
	setne	(%rdx)
	leave
	ret

/* EOF */
