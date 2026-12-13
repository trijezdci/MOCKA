/* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Compiler System, Version 2612                             *
 *                                                                          *
 * Copyright (C) 1988-2000 by                                               *
 *  GMD Gesellschaft fuer Mathematik und Datenverarbeitung,                 *
 *  Ehemalige GMD Forschungsstelle an der Uni Karlsruhe;                    *
 *  [EN] German National Research Center for Computer Science,              *
 *  Former GMD Research Lab at the University of Karlsruhe.                 *
 *                                                                          *
 * Copyright (C) 2001-2018 by                                               *
 *  Fraunhofer-Gesellschaft zur Foerderung der angewandten Forschung;       *
 *  [EN] Fraunhofer Society for the Advancement of Applied Research.        *
 *                                                                          *
 * Copyright (C) 2026 by Benjamin Kowarsch                                  *
 * ------------------------------------------------------------------------ */

/* ************************************************************************ *
 * MOCKA Runtime System for AMD64 / x86-64 (Status: 2026-12-08)             *
 * ************************************************************************ */

	MaxDisplay_  = 16
	DisplaySize_ = 8 * MaxDisplay_
	stderr_      = 2

	.globl	_M2ROOT  # Imports
	.globl	write
	.globl	exit
	.globl	__errno_location

	.globl	main     # Exports
	.globl	GetArgs
	.globl	GetEnv
	.globl	ErrNo
	.globl	exit_
	.globl	ReturnErr_
	.globl	BoundErr_
	.globl	CaseErr_
	.globl	Transfer_
	.globl	NewProcess_
	.globl	RealOne_
	.globl	RealLog2e_
	.globl	RealLn2_
	.globl	TwoExp31_
	.globl	TwoExp32_
	.globl	TwoExp64_
	.globl	TwoExp63_
	.globl	fpucw_round_to_nearest
	.globl	fpucw_round_to_zero
	.globl	fpucw_round_to_inf
	.globl	fpucw_round_to_neginf

# Cardinal LOG2 / POW2 / LOG10 / POW10
	.globl	Log2_16_
	.globl	Log2_32_
	.globl	Log2_64_
	.globl	Pow2_16_
	.globl	Pow2_32_
	.globl	Pow2_64_
	.globl	Log10_16_
	.globl	Log10_32_
	.globl	Log10_64_
	.globl	Pow10_16_
	.globl	Pow10_32_
	.globl	Pow10_64_

	.comm	argv_, 8, 8
	.comm	argc_, 4, 4
	.comm	env_, 8, 8
	.comm	DISPLAY_, DisplaySize_, 8
	.comm	spsave_, 8, 8
	.comm	bpsave_, 8, 8
	.comm	rbxsave_, 8, 8
	.comm	fpucw_round_to_nearest, 2, 2
	.comm	fpucw_round_to_zero, 2, 2
	.comm	fpucw_round_to_inf, 2, 2
	.comm	fpucw_round_to_neginf, 2, 2

	.text
main:
	pushq	%rbp
	movq	%rsp, %rbp
	movq	%rbx, rbxsave_(%rip)
	movq	%rsp, spsave_(%rip)
	movq	%rbp, bpsave_(%rip)

	movl	%edi, argc_(%rip)
	movq	%rsi, argv_(%rip)
	movq	%rdx, env_(%rip)

	fnstcw	fpucw_round_to_nearest(%rip)
	movw	fpucw_round_to_nearest(%rip), %ax
	andw	$0xf3ff, %ax
	movw	%ax, fpucw_round_to_nearest(%rip)
	orw	$0x0400, %ax
	movw	%ax, fpucw_round_to_neginf(%rip)
	orw	$0x0c00, %ax
	movw	%ax, fpucw_round_to_zero(%rip)
	andw	$0xfbff, %ax
	movw	%ax, fpucw_round_to_inf(%rip)
	fldcw	fpucw_round_to_zero(%rip)

	call	_M2ROOT

.Lret_:
	movq	rbxsave_(%rip), %rbx
	xorl	%edi, %edi
	call	exit
	leave
	ret

# IMPLEMENTATION MODULE Arguments
# PROCEDURE GetArgs (VAR argc: SHORTCARD; VAR argv: ArgTable)
GetArgs:
	movl	argc_(%rip), %ecx
	movw	%cx, (%rdi)
	movq	argv_(%rip), %rcx
	movq	%rcx, (%rsi)
	ret

# PROCEDURE GetEnv (VAR env: ArgTable)
GetEnv:
	movq	env_(%rip), %rcx
	movq	%rcx, (%rdi)
	ret

# IMPLEMENTATION MODULE ErrNumbers
# PROCEDURE ErrNo () : SHORTCARD
ErrNo:
	pushq	%rbp
	movq	%rsp, %rbp
	call	__errno_location
	movzwl	(%rax), %eax
	leave
	ret

# IMPLEMENTATION MODULE SYSTEM
# PROCEDURE HALT
exit_:
	movq	spsave_(%rip), %rsp
	movq	bpsave_(%rip), %rbp
	jmp	.Lret_

# PROCEDURE TRANSFER (VAR from, to: ADDRESS)
Transfer_:
	movq	8(%rsp), %rax		# rax := ADR(from)
	movq	16(%rsp), %rdx		# rdx := ADR(to)

	pushq	%rbp			# save base pointer
	subq	$DisplaySize_, %rsp	# save display vector
	movl	$MaxDisplay_, %ecx
	leaq	DISPLAY_(%rip), %rsi
	movq	%rsp, %rdi
	cld
	rep	movsq

	movq	%rsp, (%rax)		# switch stack pointer
	movq	(%rdx), %rsp

	movl	$MaxDisplay_, %ecx	# restore display vector
	movq	%rsp, %rsi
	leaq	DISPLAY_(%rip), %rdi
	cld
	rep	movsq
	addq	$DisplaySize_, %rsp

	popq	%rbp			# restore base pointer
	ret

# PROCEDURE NEWPROCESS (p: PROC; a: ADDRESS; s: CARDINAL; VAR co: ADDRESS)
NewProcess_:
	movq	16(%rsp), %rax		# rax := a (Start of Workspace)
	movl	24(%rsp), %ecx		# rcx := s (Workspace size)
	addq	%rcx, %rax		# rax := a + s (End of Workspace)
	andq	$-16, %rax		# 16-byte align End of Workspace

	leaq	exit_(%rip), %rcx
	movq	%rcx, -8(%rax)		# Exit of Coroutine

	movq	8(%rsp), %rcx		# Start of Procedure
	movq	%rcx, -16(%rax)

	movq	$0, -24(%rax)		# Saved %rbp

	movl	$MaxDisplay_, %ecx	# copy display vector
	leaq	DISPLAY_(%rip), %rsi
	leaq	-24-DisplaySize_(%rax), %rdi
	movq	32(%rsp), %rdx		# rdx := ADR(co)
	movq	%rdi, (%rdx)		# result
	cld
	rep	movsq
	ret

# Cardinal LOG2 / POW2 / LOG10 / POW10 helpers

Log2_16_:
	movzwl	8(%rsp), %eax
	testl	%eax, %eax
	jnz	.Llog2_16_ok
	xorl	%ecx, %ecx
	divl	%ecx
.Llog2_16_ok:
	bsrl	%eax, %eax
	ret

Log2_32_:
	movl	8(%rsp), %eax
	testl	%eax, %eax
	jnz	.Llog2_32_ok
	xorl	%ecx, %ecx
	divl	%ecx
.Llog2_32_ok:
	bsrl	%eax, %eax
	ret

Log2_64_:
	movq	8(%rsp), %rax
	testq	%rax, %rax
	jnz	.Llog2_64_ok
	xorl	%ecx, %ecx
	divl	%ecx
.Llog2_64_ok:
	bsrq	%rax, %rax
	ret

Pow2_16_:
	movzwl	8(%rsp), %ecx
	cmpl	$16, %ecx
	jae	BoundErr_
	movl	$1, %eax
	shll	%cl, %eax
	ret

Pow2_32_:
	movl	8(%rsp), %ecx
	cmpl	$32, %ecx
	jae	BoundErr_
	movl	$1, %eax
	shll	%cl, %eax
	ret

Pow2_64_:
	movq	8(%rsp), %rcx
	cmpq	$64, %rcx
	jae	BoundErr_
	movq	$1, %rax
	shlq	%cl, %rax
	ret

Pow10_16_:
	movzwl	8(%rsp), %ecx
	cmpl	$4, %ecx
	ja	BoundErr_
	leaq	Pow10Table_(%rip), %rdx
	movl	(%rdx,%rcx,8), %eax
	ret

Pow10_32_:
	movl	8(%rsp), %ecx
	cmpl	$9, %ecx
	ja	BoundErr_
	leaq	Pow10Table_(%rip), %rdx
	movl	(%rdx,%rcx,8), %eax
	ret

Pow10_64_:
	movq	8(%rsp), %rcx
	cmpq	$19, %rcx
	ja	BoundErr_
	leaq	Pow10Table_(%rip), %rdx
	movq	(%rdx,%rcx,8), %rax
	ret

Log10_16_:
	movzwl	8(%rsp), %eax
	testl	%eax, %eax
	jnz	.Llog10_32_work
	xorl	%ecx, %ecx
	divl	%ecx

Log10_32_:
	movl	8(%rsp), %eax
	testl	%eax, %eax
	jnz	.Llog10_32_work
	xorl	%ecx, %ecx
	divl	%ecx
.Llog10_32_work:
	bsrl	%eax, %ecx
	imull	$1233, %ecx, %ecx
	shrl	$12, %ecx
	cmpl	$9, %ecx
	jae	.Llog10_32_ret
	leaq	Pow10Table_(%rip), %rdx
	cmpl	8(%rdx,%rcx,8), %eax
	jb	.Llog10_32_ret
	incl	%ecx
.Llog10_32_ret:
	movl	%ecx, %eax
	ret

Log10_64_:
	movq	8(%rsp), %rax
	testq	%rax, %rax
	jnz	.Llog10_64_ok
	xorl	%ecx, %ecx
	divl	%ecx
.Llog10_64_ok:
	bsrq	%rax, %rcx
	imulq	$1233, %rcx, %rcx
	shrq	$12, %rcx
	cmpq	$19, %rcx
	jae	.Llog10_64_ret
	leaq	Pow10Table_(%rip), %rdx
	cmpq	8(%rdx,%rcx,8), %rax
	jb	.Llog10_64_ret
	incq	%rcx
.Llog10_64_ret:
	movq	%rcx, %rax
	ret

	.data
	.balign	8
Pow10Table_:
	.quad	1
	.quad	10
	.quad	100
	.quad	1000
	.quad	10000
	.quad	100000
	.quad	1000000
	.quad	10000000
	.quad	100000000
	.quad	1000000000
	.quad	10000000000
	.quad	100000000000
	.quad	1000000000000
	.quad	10000000000000
	.quad	100000000000000
	.quad	1000000000000000
	.quad	10000000000000000
	.quad	100000000000000000
	.quad	1000000000000000000
	.quad	10000000000000000000

# RunTimeChecks

returnerr_:
	.ascii	"\012**** RUNTIME ERROR  missing return from function\n\0"
returnerrsize_ = . - returnerr_
bounderr_:
	.ascii	"\012**** RUNTIME ERROR  bound check error\n\0"
bounderrsize_ = . - bounderr_
caseerr_:
	.ascii	"\012**** RUNTIME ERROR  case expression out of range\n\0"
caseerrsize_ = . - caseerr_
	.text

ReturnErr_:
	leaq	returnerr_(%rip), %rsi
	movl	$returnerrsize_, %edx
RuntimeErr_:
	andq	$-16, %rsp
	movl	$stderr_, %edi
	call	write
	xorl	%ecx, %ecx
	divl	%ecx
	ret

BoundErr_:
	leaq	bounderr_(%rip), %rsi
	movl	$bounderrsize_, %edx
	jmp	RuntimeErr_

CaseErr_:
	leaq	caseerr_(%rip), %rsi
	movl	$caseerrsize_, %edx
	jmp	RuntimeErr_

	.data
	.balign	4
RealOne_:
	.single	0r0.1E1
	.balign	8
RealLog2e_:
	.double	0r0.144269504088896340737E1
RealLn2_:
	.double	0r0.69314718055994530941E0
TwoExp32_:
	.double	0r0.4294967296E10
TwoExp31_:
	.double	0r0.2147483648E10
TwoExp64_:
	.double	0r0.18446744073709551616E20
TwoExp63_:
	.double	0r0.9223372036854775808E19

# EOF
