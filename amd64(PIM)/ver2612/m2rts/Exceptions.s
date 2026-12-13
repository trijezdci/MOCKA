/* IMPLEMENTATION MODULE Exceptions (AMD64 / x86-64) */

	MaxDisplay_ = 16		/* same as M2RTS.s */

	.globl	_SetJmp
	.globl	_LongJmp

	.text
	.balign 8

/* PROCEDURE SetJmp (VAR exc : Exception) : LONGINT; */
/* Internal M2 procedure: exc address at 8(%rsp) */
_SetJmp:
	movq	8(%rsp), %rax		/* rax := ADR(exc) */
	movq	%rbx, 0(%rax)
	movq	%rbp, 8(%rax)
	leaq	8(%rsp), %rdx		/* caller rsp */
	movq	%rdx, 16(%rax)
	movq	0(%rsp), %rdx		/* return address */
	movq	%rdx, 24(%rax)
	movq	%r12, 32(%rax)
	movq	%r13, 40(%rax)
	movq	%r14, 48(%rax)
	movq	%r15, 56(%rax)
	leaq	64(%rax), %rdi
	leaq	DISPLAY_(%rip), %rsi
	movl	$MaxDisplay_, %ecx
	cld
	rep	movsq
	xorl	%eax, %eax
	ret

	.balign 8

/* PROCEDURE LongJmp (VAR exc : Exception; val : LONGINT); */
/* Internal M2 procedure: exc address at 8(%rsp), val at 16(%rsp) */
_LongJmp:
	movq	8(%rsp), %rdx		/* rdx := ADR(exc) */
	movl	16(%rsp), %eax		/* eax := val */
	testl	%eax, %eax
	jne	.L1
	movl	$1, %eax
.L1:
	leaq	64(%rdx), %rsi
	leaq	DISPLAY_(%rip), %rdi
	movl	$MaxDisplay_, %ecx
	cld
	rep	movsq

	movq	0(%rdx), %rbx
	movq	8(%rdx), %rbp
	movq	16(%rdx), %rsp
	movq	32(%rdx), %r12
	movq	40(%rdx), %r13
	movq	48(%rdx), %r14
	movq	56(%rdx), %r15
	jmp	*24(%rdx)

/* EOF */
